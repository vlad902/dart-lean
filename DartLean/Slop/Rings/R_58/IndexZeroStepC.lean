module

public import DartLean.Slop.Rings.R_58.IndexZeroStepD
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DartLean

/-! # The primary components and an operator with no least support

Let `D` satisfy `R_58.Hyp D` on an infinite-dimensional `V`.  By `mem_torsion` every vector
is torsion; by `exists_ker_pow_succ_le` every primary component `C_π = ker π(D)^{M_π}` is
finite-dimensional, so infinitely many are nonzero.  Enumerate them as `C₀, C₁, …` with the
`D`-commuting projections `Eᵢ` (Fitting splittings).

* `R_58.Components`: such an enumeration; `exists_components`.
* `Components.finite_support`: a finite-dimensional subspace meets only finitely many `Eᵢ`.
* `Components.offDiag_eq_zero` (Sylvester, homogeneous form): if `[P, D]` has finite rank then
  `Eⱼ P Eᵢ = 0` for all `i ≠ j` with `j` outside a finite set.
* `exists_no_least`: the operator `y = Σᵢ φᵢ(Eᵢ ·) f_{fib i}` (fibres `fib i = (unpair i).1`) and
  the `D`-commuting idempotents `G r = Σ_{fib i < r} Eᵢ` satisfy `y G r ∈ F` for all `r`, but no
  `P` with `[P, D] ∈ F`, `y (1 − P) ∈ F` and `P G r ∈ F` for all `r` exists.

This is a fibre argument, organised so that neither the
classification of the idempotents commuting with `D` nor the commutativity of `C(d)` is needed. -/

namespace R_58

open LinearMap Submodule Polynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {D : Module.End k V}

theorem commute_aeval_of_commute {B : Module.End k V} (h : Commute B D) (p : k[X]) :
    Commute B (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right a B).mul_right (h.pow_right n)

/-- Kernel and range of a polynomial in `D` are `D`-invariant. -/
theorem ker_aeval_invariant (p : k[X]) : ∀ x ∈ ker (aeval D p), D x ∈ ker (aeval D p) :=
  fun x hx => by
    rw [mem_ker] at hx ⊢
    have := DartLean.R_58.aeval_comm D p X x
    rw [aeval_X] at this
    rw [this, hx, map_zero]

theorem range_aeval_invariant (p : k[X]) : ∀ x ∈ range (aeval D p), D x ∈ range (aeval D p) := by
  rintro _ ⟨u, rfl⟩
  refine ⟨D u, ?_⟩
  have := DartLean.R_58.aeval_comm D p X u
  rw [aeval_X] at this
  exact this

/-- A system of nonzero primary components, indexed by `ℕ`. -/
structure Components (D : Module.End k V) where
  π : ℕ → k[X]
  M : ℕ → ℕ
  irr : ∀ i, Irreducible (π i)
  monic : ∀ i, (π i).Monic
  inj : Function.Injective π
  compl : ∀ i, IsCompl (ker (aeval D (π i ^ M i))) (range (aeval D (π i ^ M i)))
  ne_bot : ∀ i, ker (aeval D (π i ^ M i)) ≠ ⊥
  fin : ∀ i, FiniteDimensional k (ker (aeval D (π i ^ M i)))

namespace Components

variable (cs : Components D)

/-- The `i`-th component. -/
noncomputable def C (i : ℕ) : Submodule k V := ker (aeval D (cs.π i ^ cs.M i))

/-- The projection onto the `i`-th component along the Fitting complement. -/
noncomputable def E (i : ℕ) : Module.End k V := (cs.C i).projection _ (cs.compl i)

theorem E_mem (i : ℕ) (v : V) : cs.E i v ∈ cs.C i := projection_apply_mem _ _

theorem E_of_mem {i : ℕ} {v : V} (hv : v ∈ cs.C i) : cs.E i v = v :=
  projection_apply_of_mem_left _ hv

theorem E_comm (i : ℕ) : Commute (cs.E i) D :=
  projection_mul_comm (cs.compl i) (range_aeval_invariant _) (ker_aeval_invariant _)

theorem E_aeval (i : ℕ) (p : k[X]) (v : V) : cs.E i (aeval D p v) = aeval D p (cs.E i v) := by
  have := (commute_aeval_of_commute (cs.E_comm i) p).eq
  exact LinearMap.congr_fun this v

theorem isCoprime_pow {i j : ℕ} (hij : i ≠ j) (a b : ℕ) :
    IsCoprime (cs.π i ^ a) (cs.π j ^ b) := by
  refine IsCoprime.pow ((cs.irr i).coprime_iff_not_dvd.mpr fun hdvd => hij (cs.inj ?_))
  exact eq_of_monic_of_associated (cs.monic i) (cs.monic j)
    ((cs.irr i).associated_of_dvd (cs.irr j) hdvd)

/-- A polynomial coprime to `π j` acts bijectively on `C j`. -/
theorem exists_preimage_of_coprime {j : ℕ} {q : k[X]} (hq : IsCoprime q (cs.π j ^ cs.M j))
    {v : V} (hv : v ∈ cs.C j) : ∃ u ∈ cs.C j, aeval D q u = v := by
  obtain ⟨a, b, hab⟩ := hq
  refine ⟨aeval D a v, ?_, ?_⟩
  · rw [C, mem_ker, DartLean.R_58.aeval_comm, mem_ker.mp hv, map_zero]
  · have : aeval D (a * q + b * cs.π j ^ cs.M j) v = v := by rw [hab, map_one]; rfl
    rw [map_add, LinearMap.add_apply, DartLean.R_58.aeval_mul_apply, DartLean.R_58.aeval_mul_apply, mem_ker.mp hv,
      map_zero, add_zero, DartLean.R_58.aeval_comm] at this
    exact this

theorem C_le_range {i j : ℕ} (hij : i ≠ j) : cs.C j ≤ range (aeval D (cs.π i ^ cs.M i)) := by
  intro v hv
  obtain ⟨u, -, hu⟩ := cs.exists_preimage_of_coprime (cs.isCoprime_pow hij _ _) hv
  exact ⟨u, hu⟩

theorem E_of_mem_ne {i j : ℕ} (hij : i ≠ j) {v : V} (hv : v ∈ cs.C j) : cs.E i v = 0 :=
  projection_apply_of_mem_right _ (cs.C_le_range hij hv)

theorem E_E {i j : ℕ} (hij : i ≠ j) (v : V) : cs.E i (cs.E j v) = 0 :=
  cs.E_of_mem_ne hij (cs.E_mem j v)

/-- If `q(D) v = 0` and `π i ∤ q` then `Eᵢ v = 0`. -/
theorem E_eq_zero_of_not_dvd {q : k[X]} {v : V} (hv : aeval D q v = 0) {i : ℕ}
    (hi : ¬ cs.π i ∣ q) : cs.E i v = 0 := by
  have hcop : IsCoprime (cs.π i ^ cs.M i) q :=
    ((cs.irr i).coprime_iff_not_dvd.mpr hi).pow_left
  have hdisj := Polynomial.disjoint_ker_aeval_of_isCoprime D hcop
  refine (Submodule.disjoint_def.mp hdisj) _ (cs.E_mem i v) ?_
  rw [mem_ker, ← cs.E_aeval, hv, map_zero]

/-- Only finitely many `π i` divide a nonzero `q`. -/
theorem finite_dvd {q : k[X]} (hq : q ≠ 0) : {i | cs.π i ∣ q}.Finite := by
  classical
  refine Set.Finite.subset (((UniqueFactorizationMonoid.normalizedFactors q).toFinset.finite_toSet).preimage
    (cs.inj.injOn)) fun i hi => ?_
  obtain ⟨g, hg, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hq (cs.irr i) hi
  have hg0 : g ≠ 0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hg
  have hgm : g.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor g hg]
    exact monic_normalize hg0
  rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
    eq_of_monic_of_associated (cs.monic i) hgm hassoc]
  exact hg

end Components

/-- A finite-dimensional subspace is killed by one nonzero polynomial (every vector is torsion). -/
theorem exists_annihilator (hD : Hyp D) (W : Submodule k V) [FiniteDimensional k W] :
    ∃ q : k[X], q ≠ 0 ∧ ∀ w ∈ W, aeval D q w = 0 := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := W)).mp inferInstance
  have hq : ∀ v : V, ∃ q : k[X], q ≠ 0 ∧ aeval D q v = 0 := fun v => mem_torsion hD v
  choose q hq0 hqv using hq
  refine ⟨∏ v ∈ s, q v, Finset.prod_ne_zero_iff.mpr fun v _ => hq0 v, fun w hw => ?_⟩
  have hle : W ≤ ker (aeval D (∏ v ∈ s, q v)) := by
    rw [← hs, span_le]
    intro v hv
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem q hv
    rw [SetLike.mem_coe, mem_ker, hr, mul_comm, DartLean.R_58.aeval_mul_apply, hqv, map_zero]
  exact hle hw

theorem ker_aeval_eq_of_associated {a b : k[X]} (h : Associated a b) :
    ker (aeval D a) = ker (aeval D b) := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm, map_mul, Module.End.mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot]
  rw [LinearMap.ker_eq_bot]
  exact ((Module.End.isUnit_iff _).mp ((Units.isUnit u).map (aeval D))).injective

/-- **There are infinitely many nonzero primary components** (on an infinite-dimensional `V`). -/
theorem exists_components (hD : Hyp D) (hinf : ¬ FiniteDimensional k V) :
    Nonempty (Components D) := by
  classical
  have hM : ∀ p : k[X], ∃ M : ℕ, p ≠ 0 → (0 < M ∧
      IsCompl (ker (aeval D (p ^ M))) (range (aeval D (p ^ M))) ∧
      ∀ n, M ≤ n → ker (aeval D (p ^ n)) = ker (aeval D (p ^ M))) := fun p => by
    by_cases hp : p = 0
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨M, h⟩ := exists_isCompl_ker_range' hD hp
      exact ⟨M, fun _ => h⟩
  choose M hM using hM
  set S : Set k[X] := {π | π.Monic ∧ Irreducible π ∧ ker (aeval D (π ^ M π)) ≠ ⊥} with hSdef
  have hS : S.Infinite := by
    intro hfin
    have : Finite S := hfin.to_subtype
    have hfd : ∀ π : S, FiniteDimensional k (ker (aeval D ((π : k[X]) ^ M π))) := fun π =>
      hD.fin _ (pow_ne_zero _ π.property.2.1.ne_zero)
    set U := ⨆ π : S, ker (aeval D ((π : k[X]) ^ M π)) with hU
    have : FiniteDimensional k U := Submodule.finiteDimensional_iSup _
    have key : ∀ q : k[X], q ≠ 0 → ker (aeval D q) ≤ U := by
      intro q
      induction q using UniqueFactorizationMonoid.induction_on_coprime with
      | h0 => intro h; exact absurd rfl h
      | h1 hu =>
        intro _
        rw [LinearMap.ker_eq_bot.mpr
          ((Module.End.isUnit_iff _).mp (hu.map (aeval D))).injective]
        exact bot_le
      | hpr i hp =>
        rename_i p
        intro _
        have hp0 : p ≠ 0 := hp.ne_zero
        set π := normalize p with hπ
        have hπm : π.Monic := monic_normalize hp0
        have hπi : Irreducible π := (normalize_associated p).symm.irreducible hp.irreducible
        have hπ0 : π ≠ 0 := hπi.ne_zero
        rw [ker_aeval_eq_of_associated ((normalize_associated p).symm.pow_pow (n := i))]
        have h1 : ker (aeval D (π ^ i)) ≤ ker (aeval D (π ^ M π)) := by
          rw [← (hM π hπ0).2.2 (max i (M π)) (le_max_right _ _)]
          intro v hv
          rw [mem_ker] at hv ⊢
          rw [show max i (M π) = (max i (M π) - i) + i by omega, pow_add, DartLean.R_58.aeval_mul_apply, hv,
            map_zero]
        refine h1.trans ?_
        by_cases hne : ker (aeval D (π ^ M π)) = ⊥
        · rw [hne]; exact bot_le
        · exact le_iSup (fun π : S => ker (aeval D ((π : k[X]) ^ M π))) ⟨π, hπm, hπi, hne⟩
      | hcp hxy ihx ihy =>
        rename_i x y
        intro hxy0
        rw [← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hxy.isCoprime]
        exact sup_le (ihx (left_ne_zero_of_mul hxy0)) (ihy (right_ne_zero_of_mul hxy0))
    have htop : U = ⊤ := eq_top_iff.mpr fun v _ => by
      obtain ⟨q, hq, hv⟩ := mem_torsion hD v
      exact key q hq hv
    exact hinf (Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv))
  set e := hS.natEmbedding
  have he : ∀ i, (e i : k[X]) ∈ S := fun i => (e i).property
  exact ⟨{
    π := fun i => (e i : k[X])
    M := fun i => M (e i)
    irr := fun i => (he i).2.1
    monic := fun i => (he i).1
    inj := fun i j h => e.injective (Subtype.ext h)
    compl := fun i => (hM _ (he i).2.1.ne_zero).2.1
    ne_bot := fun i => (he i).2.2
    fin := fun i => hD.fin _ (pow_ne_zero _ (he i).2.1.ne_zero) }⟩

namespace Components

variable (cs : Components D)

/-- **A finite-dimensional subspace meets only finitely many components.** -/
theorem finite_support (hD : Hyp D) (W : Submodule k V) [FiniteDimensional k W] :
    {i | ∃ w ∈ W, cs.E i w ≠ 0}.Finite := by
  obtain ⟨q, hq, hW⟩ := exists_annihilator hD W
  refine (cs.finite_dvd hq).subset fun i ⟨w, hw, hne⟩ => ?_
  by_contra hdvd
  exact hne (cs.E_eq_zero_of_not_dvd (hW w hw) hdvd)

theorem finite_support_vec (hD : Hyp D) (v : V) : {i | cs.E i v ≠ 0}.Finite :=
  (cs.finite_support hD (span k {v})).subset fun _ hi =>
    ⟨v, Submodule.mem_span_singleton_self v, hi⟩

/-! ### The operator with no least support -/

variable (hD : Hyp D)

/-- `v ↦ (Eᵢ v)ᵢ`, a finitely supported family. -/
noncomputable def Φ : V →ₗ[k] (ℕ →₀ V) where
  toFun v := Finsupp.ofSupportFinite (fun i => cs.E i v) (cs.finite_support_vec hD v)
  map_add' v w := by
    ext i
    rw [Finsupp.add_apply]
    exact map_add (cs.E i) v w
  map_smul' c v := by
    ext i
    rw [Finsupp.smul_apply]
    exact map_smul (cs.E i) c v

theorem Φ_apply (v : V) (i : ℕ) : cs.Φ hD v i = cs.E i v := rfl

theorem support_Φ_subset {v : V} {s : Finset ℕ} (hs : ∀ i, cs.E i v ≠ 0 → i ∈ s) :
    (cs.Φ hD v).support ⊆ s := fun i hi => hs i (Finsupp.mem_support_iff.mp hi)

/-- The fibre of an index. -/
def fib (i : ℕ) : ℕ := (Nat.unpair i).1

/-- `G r = Σ_{fib i < r} Eᵢ`. -/
noncomputable def G (r : ℕ) : Module.End k V :=
  (Finsupp.lsum k fun i => if fib i < r then LinearMap.id else 0) ∘ₗ cs.Φ hD

theorem G_eq_sum (r : ℕ) {v : V} {s : Finset ℕ} (hs : ∀ i, cs.E i v ≠ 0 → i ∈ s) :
    cs.G hD r v = ∑ i ∈ s, if fib i < r then cs.E i v else 0 := by
  rw [G, LinearMap.comp_apply, Finsupp.lsum_apply,
    Finsupp.sum_of_support_subset _ (cs.support_Φ_subset hD hs) _ fun i _ => map_zero _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Φ_apply]
  split_ifs <;> rfl

theorem E_G (r j : ℕ) (v : V) : cs.E j (cs.G hD r v) = if fib j < r then cs.E j v else 0 := by
  classical
  set s := (cs.finite_support_vec hD v).toFinset ∪ {j}
  have hs : ∀ i, cs.E i v ≠ 0 → i ∈ s := fun i hi =>
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hi)
  rw [cs.G_eq_sum hD r hs, map_sum, Finset.sum_eq_single j]
  · split_ifs
    · exact cs.E_of_mem (cs.E_mem j v)
    · exact map_zero _
  · intro i _ hij
    split_ifs
    · exact cs.E_E (Ne.symm hij) v
    · exact map_zero _
  · intro h
    exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self j)) h

theorem G_eq_sum' (r : ℕ) {v w : V} {s : Finset ℕ} (hs : ∀ i, cs.E i v ≠ 0 → i ∈ s)
    (hw : ∀ i, cs.E i w = if fib i < r then cs.E i v else 0) :
    cs.G hD r w = ∑ i ∈ s, if fib i < r then cs.E i v else 0 := by
  have hs' : ∀ i, cs.E i w ≠ 0 → i ∈ s := fun i hi => by
    rw [hw] at hi
    split_ifs at hi
    · exact hs i hi
    · exact absurd rfl hi
  rw [cs.G_eq_sum hD r hs']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw]
  split_ifs <;> rfl

theorem G_idem (r : ℕ) : IsIdempotentElem (cs.G hD r) := by
  classical
  refine LinearMap.ext fun v => ?_
  set s := (cs.finite_support_vec hD v).toFinset
  have hs : ∀ i, cs.E i v ≠ 0 → i ∈ s := fun i hi => (Set.Finite.mem_toFinset _).mpr hi
  rw [mul_apply_eq_comp, cs.G_eq_sum' hD r hs (cs.E_G hD r · v), cs.G_eq_sum hD r hs]

theorem G_comm (r : ℕ) : Commute (cs.G hD r) D := by
  classical
  refine LinearMap.ext fun v => ?_
  set s := (cs.finite_support_vec hD v).toFinset
  have hs : ∀ i, cs.E i v ≠ 0 → i ∈ s := fun i hi => (Set.Finite.mem_toFinset _).mpr hi
  have hs' : ∀ i, cs.E i (D v) ≠ 0 → i ∈ s := fun i hi => by
    refine hs i fun h0 => hi ?_
    rw [← mul_apply_eq_comp, (cs.E_comm i).eq, mul_apply_eq_comp, h0, map_zero]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, cs.G_eq_sum hD r hs', cs.G_eq_sum hD r hs,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_apply_eq_comp, (cs.E_comm i).eq, mul_apply_eq_comp]
  · exact (map_zero D).symm

theorem G_of_mem {r i : ℕ} (hi : fib i < r) {c : V} (hc : c ∈ cs.C i) : cs.G hD r c = c := by
  have hs : ∀ j, cs.E j c ≠ 0 → j ∈ ({i} : Finset ℕ) := fun j hj => by
    by_contra hji
    exact hj (cs.E_of_mem_ne (by simpa using hji) hc)
  rw [cs.G_eq_sum hD r hs, Finset.sum_singleton, ite_eq_left hi, cs.E_of_mem hc]

include hD in
/-- **Homogeneous Sylvester.** If `[P, D]` has finite rank, then `Eⱼ P Eᵢ = 0` for all `i ≠ j`
with `j` outside a finite set. -/
theorem offDiag_eq_zero {P : Module.End k V} (hP : (P * D - D * P).HasFiniteRange) :
    ∃ R : Set ℕ, R.Finite ∧ ∀ j ∉ R, ∀ i, i ≠ j → ∀ x ∈ cs.C i, cs.E j (P x) = 0 := by
  have hW : FiniteDimensional k (range (P * D - D * P)) :=
    Module.Finite.iff_fg.mpr (hasFiniteRange_iff_range.mp hP)
  refine ⟨_, cs.finite_support hD (range (P * D - D * P)), fun j hj i hij x hx => ?_⟩
  have h0 : cs.E j * (P * D - D * P) = 0 := LinearMap.ext fun v => by
    by_contra hne
    exact hj ⟨_, ⟨v, rfl⟩, hne⟩
  have hg : Commute (cs.E j * P) D := by
    change cs.E j * P * D = D * (cs.E j * P)
    rw [mul_sub, sub_eq_zero] at h0
    rw [mul_assoc, h0, ← mul_assoc, (cs.E_comm j).eq, mul_assoc]
  obtain ⟨u, -, hu⟩ := cs.exists_preimage_of_coprime (cs.isCoprime_pow (Ne.symm hij) _ _) hx
  have := LinearMap.congr_fun (commute_aeval_of_commute hg (cs.π j ^ cs.M j)).eq u
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp] at this
  rw [← hu, this]
  exact mem_ker.mp (cs.E_mem j (P u))

include cs hD in
/-- **No least support.** There are `y` and `D`-commuting idempotents `G r` with
`y G r ∈ F` for all `r`, such that no `P` with `[P, D] ∈ F`, `y (1 − P) ∈ F` and `P G r ∈ F` for
all `r` exists. -/
theorem no_least : ∃ (y : Module.End k V) (G : ℕ → Module.End k V),
    (∀ r, IsIdempotentElem (G r)) ∧ (∀ r, Commute (G r) D) ∧
    (∀ r, (y * G r).HasFiniteRange) ∧
    ∀ P : Module.End k V, (P * D - D * P).HasFiniteRange → (y - y * P).HasFiniteRange →
      (∀ r, (P * G r).HasFiniteRange) → False := by
  classical
  -- a nonzero vector and a functional in each component
  have hc : ∀ i, ∃ x ∈ cs.C i, x ≠ 0 := fun i => Submodule.exists_mem_ne_zero_of_ne_bot (cs.ne_bot i)
  choose c hcC hc0 using hc
  have hφ : ∀ i, ∃ φ : Module.Dual k V, φ (c i) ≠ 0 := fun i => by
    by_contra h
    push Not at h
    exact hc0 i ((Module.forall_dual_apply_eq_zero_iff k (c i)).mp h)
  choose φ hφ using hφ
  set τ : ℕ → ℕ := fun m => Nat.pair m 0 with hτdef
  have hτ : Function.Injective τ := fun a b h => by
    have := congrArg (fun n => (Nat.unpair n).1) h
    simpa [τ] using this
  set f : ℕ → V := fun m => c (τ m) with hfdef
  let Ψ : V →ₗ[k] (ℕ →₀ k) :=
    { toFun := fun v => Finsupp.ofSupportFinite (fun i => φ i (cs.E i v))
        ((cs.finite_support_vec hD v).subset fun i hi h0 => hi (by
          change φ i (cs.E i v) = 0
          rw [h0, map_zero]))
      map_add' := fun v w => by
        ext i
        rw [Finsupp.add_apply]
        change φ i (cs.E i (v + w)) = φ i (cs.E i v) + φ i (cs.E i w)
        rw [map_add, map_add]
      map_smul' := fun a v => by
        ext i
        rw [Finsupp.smul_apply]
        change φ i (cs.E i (a • v)) = a • φ i (cs.E i v)
        rw [map_smul, map_smul] }
  set y : Module.End k V := Finsupp.linearCombination k (fun i => f (fib i)) ∘ₗ Ψ with hydef
  have hΨ : ∀ v i, Ψ v i = φ i (cs.E i v) := fun v i => rfl
  have hy : ∀ (v : V) (s : Finset ℕ), (∀ i, cs.E i v ≠ 0 → i ∈ s) →
      y v = ∑ i ∈ s, φ i (cs.E i v) • f (fib i) := by
    intro v s hs
    have hsub : (Ψ v).support ⊆ s := fun i hi => hs i fun h0 =>
      Finsupp.mem_support_iff.mp hi (by rw [hΨ, h0, map_zero])
    rw [hydef, LinearMap.comp_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (Ψ v) hsub (fun i a => a • f (fib i))
        fun i _ => zero_smul k _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ]
  refine ⟨y, cs.G hD, cs.G_idem hD, cs.G_comm hD, fun r => ?_, fun P hP hyP hPG => ?_⟩
  · refine hasFiniteRange_iff_range.mpr
      (Submodule.FG.of_le (fg_span ((Set.finite_Iio r).image f)) ?_)
    rintro _ ⟨v, rfl⟩
    set s := (cs.finite_support_vec hD v).toFinset
    have hs : ∀ i, cs.E i (cs.G hD r v) ≠ 0 → i ∈ s := fun i hi => by
      rw [cs.E_G] at hi
      split_ifs at hi
      · exact (Set.Finite.mem_toFinset _).mpr hi
      · exact absurd rfl hi
    rw [mul_apply_eq_comp, hy _ s hs]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [cs.E_G]
    split_ifs with hi
    · exact Submodule.smul_mem _ _ (subset_span ⟨fib i, hi, rfl⟩)
    · rw [map_zero, zero_smul]
      exact Submodule.zero_mem _
  · obtain ⟨R₁, hR₁fin, hR₁⟩ := cs.offDiag_eq_zero hD hP
    have hR₂ : ∀ m, ∃ R : Set ℕ, R.Finite ∧
        ∀ j ∉ R, ∀ i, fib i = m → ∀ x ∈ cs.C i, cs.E j (P x) = 0 := by
      intro m
      have hW : FiniteDimensional k (range (P * cs.G hD (m + 1))) :=
        Module.Finite.iff_fg.mpr (hasFiniteRange_iff_range.mp (hPG (m + 1)))
      refine ⟨_, cs.finite_support hD (range (P * cs.G hD (m + 1))), fun j hj i hi x hx => ?_⟩
      by_contra hne
      refine hj ⟨P x, ⟨x, ?_⟩, hne⟩
      rw [mul_apply_eq_comp, cs.G_of_mem hD (by omega) hx]
    choose R₂ hR₂fin hR₂ using hR₂
    have hpick : ∀ m, ∃ i, fib i = m ∧ i ∉ R₁ ∧ i ∉ R₂ m := by
      intro m
      have hinf : (Set.range (Nat.pair m)).Infinite := Set.infinite_range_of_injective
        fun a b h => by simpa using congrArg (fun n => (Nat.unpair n).2) h
      obtain ⟨_, ⟨l, rfl⟩, hl⟩ := (hinf.sdiff (hR₁fin.union (hR₂fin m))).nonempty
      exact ⟨Nat.pair m l, by simp [fib], fun h => hl (Or.inl h), fun h => hl (Or.inr h)⟩
    choose ι hιfib hιR₁ hιR₂ using hpick
    set W₃ := span k ((fun i => f (fib i)) '' R₁) with hW₃def
    have hW₃ : W₃.FG := fg_span (hR₁fin.image _)
    set W₄ := range (y - y * P) ⊔ W₃ with hW₄def
    have hW₄fd : FiniteDimensional k W₄ :=
      Module.Finite.iff_fg.mpr ((hasFiniteRange_iff_range.mp hyP).sup hW₃)
    have hyP3 : ∀ m, ∀ x ∈ cs.C (ι m), y (P x) ∈ W₃ := by
      intro m x hx
      set s := (cs.finite_support_vec hD (P x)).toFinset
      rw [hy (P x) s fun i hi => (Set.Finite.mem_toFinset _).mpr hi]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i ∈ R₁
      · exact Submodule.smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
      · have h0 : cs.E i (P x) = 0 := by
          by_cases hii : i = ι m
          · subst hii
            exact hR₂ m _ (hιR₂ m) (ι m) (hιfib m) x hx
          · exact hR₁ i hi (ι m) (Ne.symm hii) x hx
        rw [h0, map_zero, zero_smul]
        exact Submodule.zero_mem _
    have hyx : ∀ m, ∀ x ∈ cs.C (ι m), y x = φ (ι m) x • f m := by
      intro m x hx
      have hs : ∀ j, cs.E j x ≠ 0 → j ∈ ({ι m} : Finset ℕ) := fun j hj => by
        by_contra h
        exact hj (cs.E_of_mem_ne (by simpa using h) hx)
      rw [hy x {ι m} hs, Finset.sum_singleton, cs.E_of_mem hx, hιfib]
    have hf : ∀ m, f m ∈ W₄ := by
      intro m
      have h1 : (y - y * P) (c (ι m)) ∈ W₄ := mem_sup_left ⟨_, rfl⟩
      have h2 : y (P (c (ι m))) ∈ W₄ := mem_sup_right (hyP3 m _ (hcC _))
      have h3 : (y - y * P) (c (ι m)) + y (P (c (ι m))) = φ (ι m) (c (ι m)) • f m := by
        rw [LinearMap.sub_apply, mul_apply_eq_comp, sub_add_cancel, hyx m _ (hcC _)]
      have := W₄.add_mem h1 h2
      rw [h3] at this
      exact (W₄.smul_mem_iff (hφ (ι m))).mp this
    refine (Set.infinite_range_of_injective hτ).mono ?_ (cs.finite_support hD W₄)
    rintro _ ⟨m, rfl⟩
    exact ⟨f m, hf m, by rw [hfdef, cs.E_of_mem (hcC _)]; exact hc0 _⟩

end Components

/-- `Components.no_least`, packaged. On an infinite-dimensional space, an operator `D` satisfying
`Hyp D` admits `y` and `D`-commuting idempotents `G r` with `y G r ∈ F`, such that no `P` with
`[P, D] ∈ F`, `y (1 − P) ∈ F` and `P G r ∈ F` for all `r` exists. -/
theorem no_least_of_hyp (hD : Hyp D) (hinf : ¬ FiniteDimensional k V) :
    ∃ (y : Module.End k V) (G : ℕ → Module.End k V),
      (∀ r, IsIdempotentElem (G r)) ∧ (∀ r, Commute (G r) D) ∧
      (∀ r, (y * G r).HasFiniteRange) ∧
      ∀ P : Module.End k V, (P * D - D * P).HasFiniteRange → (y - y * P).HasFiniteRange →
        (∀ r, (P * G r).HasFiniteRange) → False :=
  (exists_components hD hinf).some.no_least hD

end R_58

end DartLean
