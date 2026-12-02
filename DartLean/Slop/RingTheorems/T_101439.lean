module

public import DartLean.Slop.Injectivity.FaithPage
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.RingProperties.P_148.Def
public import Mathlib.Algebra.Colimit.Module
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.RingTheorems.T_213
public import DartLean.Slop.RingTheorems.T_81
public import DartLean.Slop.RingTheorems.T_82
public import DartLean.Slop.RingTheorems.T_272
public import DartLean.Slop.RingTheorems.T_24
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

/-! # Semisimplicity in a left Noetherian left FPF right max ring

For an essential left ideal `L`, let `I` be its two-sided core. In a semiprime ring
`(R ⧸ L) × I` is faithful: a common annihilator belongs to `I` and annihilates it.
Goldie's theorem supplies a regular element in `L`, so maps from `R ⧸ L` to `R`
vanish. The FPF trace of the product is therefore furnished entirely by `I`.
The right max hypothesis forces this ideal to be the entire ring. Thus every
essential left ideal is the whole ring and the regular module is semisimple.

No published source for this mixed-side rule is known; compare Faith–Page, Camillo, and
Tuganbaev for ingredients. The argument here combines them by taking the trace on the core.
-/

universe u

/-! ## The trace of a two-sided ideal in an opposite-side max ring

A finite trace expression for one produces arbitrarily long words which survive one
extra power of the ideal. Finite branching supplies compatible surviving products.
The quotient modules by the successive ideal powers then have a nonzero direct
limit with no maximal submodule.
-/

namespace DartLean.MaxTrace

open MulOpposite

variable {R : Type u} [Ring R]

private theorem map_mem_pow (I : Ideal R) [I.IsTwoSided] (f : I →ₗ[R] R)
    {k : ℕ} {x : I} (hx : (x : R) ∈ I ^ (k + 1)) : f x ∈ I ^ k := by
  have hy : ∃ hy : (x : R) ∈ I, f ⟨x, hy⟩ ∈ I ^ k := by
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      refine ⟨I.mul_mem_left a hb, ?_⟩
      change f (a • (⟨b, hb⟩ : I)) ∈ I ^ k
      rw [map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ ha
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      refine ⟨I.add_mem ha hb, ?_⟩
      change f ((⟨a, ha⟩ : I) + ⟨b, hb⟩) ∈ I ^ k
      rw [map_add]
      exact add_mem ha' hb'
  obtain ⟨_, hy⟩ := hy
  exact hy

variable {m : ℕ}

private def Extends (I : Ideal R) (a : Fin m → I) (n : ℕ) (x : R) : ℕ → Prop
  | 0 => x ∉ I ^ (n + 1)
  | k + 1 => ∃ j, Extends I a (n + 1) ((a j : R) * x) k

private theorem extends_of_list (I : Ideal R) [I.IsTwoSided] (a : Fin m → I)
    (l : List (Fin m)) (n : ℕ) (x : R)
    (h : (l.reverse.map fun i => (a i : R)).prod * x ∉ I ^ (n + l.length + 1)) :
    Extends I a n x l.length := by
  induction l generalizing n x with
  | nil => simpa [Extends] using h
  | cons j l ih =>
    refine ⟨j, ih (n + 1) ((a j : R) * x) ?_⟩
    simpa [List.reverse_cons, mul_assoc, Nat.add_right_comm n 1 l.length, Nat.add_assoc] using h

private theorem extends_antitone (I : Ideal R) [I.IsTwoSided] (a : Fin m → I)
    (n : ℕ) (x : R) : Antitone (Extends I a n x) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k generalizing n x with
  | zero =>
    rintro ⟨j, hj⟩ hx
    apply hj
    rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (a j).property hx
  | succ k ih =>
    rintro ⟨j, hj⟩
    exact ⟨j, ih _ _ hj⟩

private theorem exists_branch (I : Ideal R) [I.IsTwoSided] (a : Fin m → I)
    (h : ∀ k, Extends I a 0 1 k) :
    ∃ (b : ℕ → I) (p : ℕ → R), p 0 = 1 ∧
      (∀ n, p (n + 1) = (b n : R) * p n) ∧ ∀ n, p n ∉ I ^ (n + 1) := by
  classical
  have next (n : ℕ) (x : R) (hx : ∀ k, Extends I a n x k) :
      ∃ j, ∀ k, Extends I a (n + 1) ((a j : R) * x) k := by
    by_contra! hbad
    choose bound hb using hbad
    let K := Finset.univ.sup bound
    obtain ⟨j, hj⟩ := hx (K + 1)
    exact hb j (extends_antitone I a _ _ (Finset.le_sup (f := bound) (Finset.mem_univ j)) hj)
  let X (n : ℕ) := {x : R // ∀ k, Extends I a n x k}
  let idx (n : ℕ) (x : X n) := (next n x x.property).choose
  let p : (n : ℕ) → X n := fun n =>
    Nat.rec ⟨1, h⟩ (fun n x => ⟨a (idx n x) * x, (next n x x.property).choose_spec⟩) n
  refine ⟨fun n => a (idx n (p n)), fun n => (p n).val, ?_, ?_, ?_⟩
  · rfl
  · intro n
    rfl
  · exact fun n => (p n).property 0

section Colimit

variable {S : Type u} [Ring S] (J : Ideal S) [J.IsTwoSided]

private abbrev Stage (n : ℕ) := S ⧸ (J ^ (n + 1) : Ideal S)

variable (d : ℕ → J)

private def step (n : ℕ) : Stage J n →ₗ[S] Stage J (n + 1) :=
  Submodule.mapQ _ _ (LinearMap.mulRight S (d n))
    (fun x hx => by
      change x * (d n : S) ∈ J ^ (n + 1 + 1)
      rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul hx (d n).property)

private def trans (i j : ℕ) (h : i ≤ j) : Stage J i →ₗ[S] Stage J j :=
  Nat.leRec (motive := fun j _ => Stage J i →ₗ[S] Stage J j)
    (LinearMap.id) (fun k _ f => (step J d k).comp f) h

omit [J.IsTwoSided] in
private theorem trans_succ {i j : ℕ} (h : i ≤ j) (h' : i ≤ j + 1) :
    trans J d i (j + 1) h' = (step J d j).comp (trans J d i j h) :=
  Nat.leRec_succ _ _ h

private instance : DirectedSystem (Stage J) (fun i j h => trans J d i j h) where
  map_self i x := by rw [trans, Nat.leRec_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [trans, Nat.leRec_self]; rfl
    | succ k h ih => rw [trans_succ J d h, trans_succ J d (hij.trans h),
        LinearMap.comp_apply, LinearMap.comp_apply, ih]

private abbrev Colimit := Module.DirectLimit (Stage J) (fun i j h => trans J d i j h)

private noncomputable def generator (n : ℕ) : Colimit J d :=
  Module.DirectLimit.of S ℕ (Stage J) _ n (Submodule.Quotient.mk 1)

private theorem of_mk (n : ℕ) (x : S) :
    Module.DirectLimit.of S ℕ (Stage J) (fun i j h => trans J d i j h) n
      (Submodule.Quotient.mk x) = x • generator J d n := by
  rw [generator, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

private theorem generator_succ (n : ℕ) : (d n : S) • generator J d (n + 1) =
    generator J d n := by
  rw [← of_mk]
  have h : trans J d n (n + 1) (Nat.le_succ n) (Submodule.Quotient.mk 1) =
      Submodule.Quotient.mk (d n : S) := by
    rw [trans_succ J d le_rfl, trans, Nat.leRec_self, LinearMap.comp_apply, LinearMap.id_apply]
    change Submodule.Quotient.mk (1 * (d n : S)) = _
    rw [one_mul]
  rw [← h, Module.DirectLimit.of_f]
  rfl

private theorem generator_mem (N : Submodule S (Colimit J d)) (hN : IsCoatom N)
    (n : ℕ) : generator J d n ∈ N := by
  by_contra hn
  have htop : N ⊔ Submodule.span S {generator J d n} = ⊤ :=
    hN.2 _ (lt_of_le_of_ne le_sup_left fun h => hn
      (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have hkill (r : S) (hr : r ∈ J ^ (n + 1)) (z : Colimit J d) : r • z ∈ N := by
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := z))
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hz : (r * s) • generator J d n = 0 := by
      rw [← of_mk, (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right _ _ hr), map_zero]
    rw [smul_add, smul_smul, hz, add_zero]
    exact N.smul_mem r hv
  have hiterate (k j : ℕ) : ∃ r ∈ J ^ k, generator J d j = r • generator J d (j + k) := by
    induction k generalizing j with
    | zero => exact ⟨1, by simp [Submodule.pow_zero, Ideal.one_eq_top], by simp⟩
    | succ k ih =>
      obtain ⟨r, hr, he⟩ := ih (j + 1)
      refine ⟨(d j : S) * r, ?_, ?_⟩
      · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul (d j).property hr
      · rw [← generator_succ J d j, he, smul_smul, show j + 1 + k = j + (k + 1) by omega]
  obtain ⟨r, hr, he⟩ := hiterate (n + 1) n
  exact hn (he ▸ hkill r hr _)

private theorem not_isCoatom (N : Submodule S (Colimit J d)) : ¬ IsCoatom N := by
  intro hN
  apply hN.1 (eq_top_iff.mpr fun z _ => ?_)
  obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [of_mk]
  exact N.smul_mem r (generator_mem J d N hN n)

private theorem generator_zero_of_max (hmax : P_148.left S) :
    generator J d 0 = 0 := by
  have hsub : Subsingleton (Colimit J d) := by
    by_contra hn
    obtain ⟨N, hN⟩ := hmax (Colimit J d) (not_subsingleton_iff_nontrivial.mp hn)
    exact not_isCoatom J d N hN
  exact Subsingleton.elim _ _

end Colimit

/-- A two-sided ideal with a finite left trace expression for one equals the ring
when every nonzero right module has a maximal submodule. -/
theorem eq_top_of_trace (I : Ideal R) [I.IsTwoSided] (hmax : P_148.right R)
    (f : Fin m → (I →ₗ[R] R)) (a : Fin m → I) (htrace : ∑ j, f j (a j) = 1) : I = ⊤ := by
  classical
  by_contra hI
  have extend (k : ℕ) {x : R} (hx : x ∉ I ^ (k + 1)) :
      ∃ j, x * (a j : R) ∉ I ^ (k + 1 + 1) := by
    by_contra! hall
    apply hx
    have he : x = ∑ j, f j (x • a j) := by
      simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, htrace, mul_one]
    rw [he]
    exact sum_mem fun j _ => map_mem_pow I (f j) (hall j)
  have levels (k : ℕ) :
      ∃ l : List (Fin m), l.length = k ∧
        (l.reverse.map fun i => (a i : R)).prod ∉ I ^ (k + 1) := by
    induction k with
    | zero =>
      exact ⟨[], rfl, by simpa [Submodule.pow_one] using fun h => hI (I.eq_top_of_isUnit_mem h isUnit_one)⟩
    | succ k ih =>
      obtain ⟨l, hl, hgood⟩ := ih
      obtain ⟨j, hj⟩ := extend k hgood
      exact ⟨j :: l, by simp [hl], by simpa [List.reverse_cons] using hj⟩
  have hext (k : ℕ) : Extends I a 0 1 k := by
    obtain ⟨l, rfl, hl⟩ := levels k
    exact extends_of_list I a l 0 1 (by simpa using hl)
  obtain ⟨b, p, hp0, hp, hn⟩ := exists_branch I a hext
  let J := NCAdicCompletion.opIdeal I
  let d : ℕ → J := fun n => ⟨op (b n : R), (b n).property⟩
  have hstage (j : ℕ) (hj : 0 ≤ j) :
      trans J d 0 j hj (Submodule.Quotient.mk 1) = Submodule.Quotient.mk (op (p j)) := by
    induction j with
    | zero => rw [trans, Nat.leRec_self, hp0]; rfl
    | succ j ih =>
      rw [trans_succ J d (Nat.zero_le j), LinearMap.comp_apply, ih]
      change Submodule.Quotient.mk (op (p j) * op (b j : R)) = _
      rw [← op_mul, hp]
  have hz := generator_zero_of_max J d hmax
  unfold generator at hz
  obtain ⟨j, hj, hjz⟩ := Module.DirectLimit.of.zero_exact hz
  rw [hstage, Submodule.Quotient.mk_eq_zero] at hjz
  apply hn j
  change op (p j) ∈ (NCAdicCompletion.opIdeal I) ^ (j + 1) at hjz
  rw [← NCAdicCompletion.opIdeal_pow, NCAdicCompletion.mem_opIdeal] at hjz
  exact hjz

end DartLean.MaxTrace

namespace DartLean

variable {R : Type u} [Ring R]

private theorem semisimple_of_semiprime_noetherian_fpf_max
    (hsp : P_11 R) (hN : P_64.left R) (hfpf : P_79.{u}.left R)
    (hmax : P_148.right R) : P_5 R := by
  have : IsNoetherianRing R := hN
  have essential_eq_top (L : Ideal R) (hL : IsEssential L) : L = ⊤ := by
    let I := Lenagan.core L
    have hfaith : FaithfulSMul R ((R ⧸ L) × I) := by
      refine ⟨fun {a b} hab => sub_eq_zero.mp (hsp (a - b) fun r => ?_)⟩
      have hzero (y : (R ⧸ L) × I) : (a - b) • y = 0 := by
        rw [sub_smul, hab y, sub_self]
      have hmem : a - b ∈ I := fun t => by
        have h := congrArg Prod.fst (hzero (Submodule.Quotient.mk t, 0))
        change (a - b) • (Submodule.Quotient.mk t : R ⧸ L) = 0 at h
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at h
        exact h
      rw [mul_assoc]
      exact congrArg (fun y : (R ⧸ L) × I => (y.2 : R))
        (hzero (0, ⟨r * (a - b), I.mul_mem_left r hmem⟩))
    obtain ⟨c, hcL, hc⟩ :=
      Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsp hN hL
    have quotient_zero (f : (R ⧸ L) →ₗ[R] R) : f = 0 := by
      have h₁ : f (Submodule.Quotient.mk 1) = 0 := by
        apply (mem_nonZeroDivisors_iff.mp hc).1
        rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero _).mpr hcL, map_zero]
      apply LinearMap.ext
      intro x
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L x
      have hr : (Submodule.Quotient.mk r : R ⧸ L) =
          r • (Submodule.Quotient.mk 1 : R ⧸ L) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hr, map_smul, h₁, smul_zero, LinearMap.zero_apply]
    obtain ⟨n, f, a, htr⟩ := FaithPage.exists_trace_eq_one
      (hfpf ((R ⧸ L) × I) inferInstance hfaith)
    let g (j : Fin n) : I →ₗ[R] R := (f j).comp (LinearMap.inr R (R ⧸ L) I)
    have hrestrict (j : Fin n) : f j (a j) = g j (a j).2 := by
      have hq := LinearMap.congr_fun
        (quotient_zero ((f j).comp (LinearMap.inl R (R ⧸ L) I))) (a j).1
      change f j ((a j).1, 0) = 0 at hq
      conv_lhs => rw [show a j = ((a j).1, 0) + (0, (a j).2) by simp, map_add, hq, zero_add]
      rfl
    have hI := MaxTrace.eq_top_of_trace I hmax g (fun j => (a j).2) (by
      simpa only [hrestrict] using htr)
    exact top_unique (hI ▸ Lenagan.core_le L)
  exact (isSemisimpleModule_iff R R).mpr ⟨fun L => by
    obtain ⟨K, hLK, hess⟩ := exists_disjoint_sup_essential L
    exact ⟨K, hLK, codisjoint_iff.mpr (essential_eq_top (L ⊔ K) hess)⟩⟩

/-- Semisimplicity is equivalent to semiprimeness, left Noetherianity, left FPF,
and the right max property together. -/
@[dart_ring_theorem]
theorem T_101439 :
    P_11 R ∧ P_64.left R ∧ P_79.{u}.left R ∧ P_148.right R ↔ P_5 R := by
  constructor
  · rintro ⟨hS, hN, hF, hM⟩
    exact semisimple_of_semiprime_noetherian_fpf_max hS hN hF hM
  · intro hS
    have : IsSemisimpleRing R := hS
    have hN : P_64.left R := (inferInstance : IsNoetherianRing R)
    exact ⟨(T_213.mp hS).2, hN, T_82 ((T_81 ⟨hN, (T_272_forward hS).2⟩).1),
      T_387 (R := Rᵐᵒᵖ) (T_24 hS).2⟩

/-- The opposite-side form of the equivalence. -/
theorem T_101439_mirror :
    P_11 R ∧ P_64.right R ∧ P_79.{u}.right R ∧ P_148.left R ↔ P_5 R := by
  have hm := T_101439 (R := Rᵐᵒᵖ)
  rw [← RingProperty.right_iff_left_op R, ← RingProperty.right_iff_left_op R,
    ← RingProperty.left_iff_right_op R] at hm
  exact ((and_congr (P_11.symmetric_iff R) Iff.rfl).trans hm).trans (P_5.symmetric_iff R).symm

end DartLean
