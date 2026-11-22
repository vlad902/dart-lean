module

public import DartLean.Slop.Dimension.AffineTrdegStep
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

@[expose] public section

/-! # König gluing of primes in a directed union of affine algebras

Let `A` be a `k`-algebra that is the union of an increasing sequence of finitely generated
subalgebras `S N`, with `A` integral over each `S N`. For primes of `A` the transcendence degree
`δ Q = trdeg k (A ⧸ Q)` can be computed at any level. The main result
`R_124.exists_prime_between` says that if `Q' ≤ Q̂` are primes with
`δ Q̂ + 2 ≤ δ Q' < ∞` and `w ∉ Q'`, there is a prime `L` with `Q' < L ≤ Q̂`, `w ∉ L` and
`δ L + 1 = δ Q'`.

Proof (in transcendence-degree form): pick a level containing `w` and an
element `g ∈ Q̂ ∖ Q'` avoiding every minimal prime of `Q' + (w)` there (prime avoidance plus the
affine dimension step); the minimal primes of `Q' + (g)` below `Q̂` form a finite nonempty inverse
system under contraction; König's lemma gives a compatible family, whose union is `L`.
-/

namespace DartLean.R_124

open CategoryTheory

/-- **König's lemma for `ℕ`-indexed inverse systems of finite nonempty types.** -/
theorem exists_compatible_seq {X : ℕ → Type*} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (f : ∀ n, X (n + 1) → X n) : ∃ x : ∀ n, X n, ∀ n, f n (x (n + 1)) = x n := by
  let F : ℕᵒᵖ ⥤ Type _ := Functor.ofOpSequence (C := Type _) (X := X) fun n => TypeCat.ofHom (f n)
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => by
    change Finite (X j.unop)
    infer_instance
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => by
    change Nonempty (X j.unop)
    infer_instance
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => u (Opposite.op n), fun n => ?_⟩
  have := hu (homOfLE (Nat.le_add_right n 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- A `k`-algebra `A` presented as an increasing union of finitely generated subalgebras over each
of which `A` is integral. -/
structure IsAffineTower (S : ℕ → Subalgebra k A) : Prop where
  mono : Monotone S
  exhaust : ∀ a : A, ∃ N, a ∈ S N
  finiteType : ∀ N, Algebra.FiniteType k (S N)
  integral : ∀ N, Algebra.IsIntegral (S N) A

/-- The inclusion between two levels. -/
abbrev lvl (S : ℕ → Subalgebra k A) {N M : ℕ} (h : S N ≤ S M) : S N →+* S M :=
  (Subalgebra.inclusion h).toRingHom

open Algebra Cardinal

/-- The transcendence degree of `A ⧸ Q` can be read off at any level. -/
theorem trdeg_under_eq (B : Subalgebra k A) [Algebra.IsIntegral B A] (Q : Ideal A) [Q.IsPrime] :
    trdeg k (B ⧸ Q.under B) = trdeg k (A ⧸ Q) := by
  have : Algebra.IsAlgebraic (B ⧸ Q.under B) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have h := TrdegQuotient.trdeg_eq_of_isAlgebraic (k := k) (B ⧸ Q.under B) (A ⧸ Q)
  simpa using h

/-- Between two levels the inclusion is integral, so contraction keeps the transcendence
degree. -/
theorem trdeg_comap_lvl_eq {S : ℕ → Subalgebra k A} (hS : IsAffineTower S) {N M : ℕ}
    (h : S N ≤ S M) (L : Ideal (S M)) [L.IsPrime] :
    trdeg k (S N ⧸ L.comap (lvl S h)) = trdeg k (S M ⧸ L) := by
  let : Algebra (S N) (S M) := (lvl S h).toAlgebra
  have : IsScalarTower k (S N) (S M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (S N) (S M) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (S N) (S M) := by
    have := hS.integral N
    refine ⟨fun x => ?_⟩
    have hx : IsIntegral (S N) (IsScalarTower.toAlgHom (S N) (S M) A x) :=
      Algebra.IsIntegral.isIntegral _
    exact (isIntegral_algHom_iff _ Subtype.val_injective).1 hx
  have : Algebra.IsIntegral (S N ⧸ L.under (S N)) (S M ⧸ L) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver L _
  have : Nontrivial (S N ⧸ L.under (S N)) := Ideal.Quotient.nontrivial_iff.2 Ideal.IsPrime.ne_top'
  have : Algebra.IsAlgebraic (S N ⧸ L.under (S N)) (S M ⧸ L) := Algebra.IsIntegral.isAlgebraic
  have h := TrdegQuotient.trdeg_eq_of_isAlgebraic (k := k) (S N ⧸ L.under (S N)) (S M ⧸ L)
  change trdeg k (S N ⧸ L.under (S N)) = _
  simpa using h

/-- A prime above `I` with the same (finite) transcendence degree as every minimal prime of `I`
is itself minimal over `I`. -/
theorem mem_minimalPrimes_of_trdeg_eq {R : Type*} [CommRing R] [Algebra k R] {I L : Ideal R}
    [L.IsPrime] (hIL : I ≤ L) {e : ℕ} (hM : ∀ M ∈ I.minimalPrimes, trdeg k (R ⧸ M) = e)
    (hL : trdeg k (R ⧸ L) = e) : L ∈ I.minimalPrimes := by
  obtain ⟨M, hM', hML⟩ := Ideal.exists_minimalPrimes_le hIL
  have : M.IsPrime := hM'.1.1
  rcases eq_or_lt_of_le hML with rfl | hlt
  · exact hM'
  · have h := TrdegQuotient.trdeg_quotient_add_one_le_of_lt (k := k) hlt
    rw [hL, hM M hM'] at h
    exact absurd (by exact_mod_cast h : e + 1 ≤ e) (by omega)

/-- **König gluing.** In an affine tower, if `Q' ≤ Q̂` are primes with
`trdeg (A ⧸ Q̂) + 2 ≤ trdeg (A ⧸ Q') < ℵ₀` and `w ∉ Q'`, there is a prime `L` with `Q' < L ≤ Q̂`,
`w ∉ L` and `trdeg (A ⧸ L) + 1 = trdeg (A ⧸ Q')`. -/
theorem exists_prime_between {S : ℕ → Subalgebra k A} (hS : IsAffineTower S)
    {Q' Qh : Ideal A} [Q'.IsPrime] [Qh.IsPrime] (hle : Q' ≤ Qh) {w : A} (hw : w ∉ Q')
    (hfin : trdeg k (A ⧸ Q') < ℵ₀) (hgap : trdeg k (A ⧸ Qh) + 2 ≤ trdeg k (A ⧸ Q')) :
    ∃ L : Ideal A, L.IsPrime ∧ Q' < L ∧ L ≤ Qh ∧ w ∉ L ∧
      trdeg k (A ⧸ L) + 1 = trdeg k (A ⧸ Q') := by
  classical
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.1
    ((le_self_add.trans hgap).trans_lt hfin : trdeg k (A ⧸ Qh) < ℵ₀)
  rw [hd, he] at hgap
  have hed : e + 2 ≤ d := by exact_mod_cast hgap
  -- an element of `Q̂ ∖ Q'`
  obtain ⟨a, haQh, haQ'⟩ : ∃ a ∈ Qh, a ∉ Q' := by
    by_contra hcon
    push Not at hcon
    have : Qh = Q' := le_antisymm hcon hle
    rw [this, hd] at he
    have : d = e := by exact_mod_cast he
    omega
  -- the base level
  obtain ⟨Na, hNa⟩ := hS.exhaust a
  obtain ⟨Nw, hNw⟩ := hS.exhaust w
  set N0 := max Na Nw
  have haN0 : a ∈ S N0 := hS.mono (le_max_left _ _) hNa
  have hwN0 : w ∈ S N0 := hS.mono (le_max_right _ _) hNw
  set T : ℕ → Subalgebra k A := fun m => S (N0 + m)
  have hTmono : Monotone T := fun m m' h => hS.mono (by omega)
  have hTint : ∀ m, Algebra.IsIntegral (T m) A := fun m => hS.integral _
  have hTft : ∀ m, Algebra.FiniteType k (T m) := fun m => hS.finiteType _
  have hTnoeth : ∀ m, IsNoetherianRing (T m) := fun m => Algebra.FiniteType.isNoetherianRing k _
  have hT0 : T 0 = S N0 := rfl
  have hT : IsAffineTower T :=
    ⟨hTmono, fun x => by
      obtain ⟨N, hN⟩ := hS.exhaust x
      exact ⟨N, hS.mono (by omega) hN⟩, hTft, hTint⟩
  have hlevel : ∀ m (Q : Ideal A) [Q.IsPrime], trdeg k (T m ⧸ Q.under (T m)) = trdeg k (A ⧸ Q) :=
    fun m Q _ => by
      have := hTint m
      exact trdeg_under_eq (T m) Q
  have hmemU : ∀ m (Q : Ideal A) (y : T m), y ∈ Q.under (T m) ↔ (y : A) ∈ Q := fun _ _ _ =>
    Iff.rfl
  -- level `0`: the minimal primes of `Q' + (w)` and prime avoidance
  set w0 : T 0 := ⟨w, hwN0⟩
  set a0 : T 0 := ⟨a, haN0⟩
  have hw0 : w0 ∉ Q'.under (T 0) := hw
  have hMw : ∀ M ∈ (Q'.under (T 0) ⊔ Ideal.span {w0}).minimalPrimes,
      trdeg k (T 0 ⧸ M) = ((d - 1 : ℕ) : Cardinal) := by
    intro M hM
    have h1 := AffineTrdegStep.trdeg_quotient_add_one_eq_of_mem_minimalPrimes (k := k) hw0 hM
    rw [hlevel, hd] at h1
    obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1
      ((le_self_add.trans h1.le).trans_lt (Cardinal.natCast_lt_aleph0) :
        trdeg k (T 0 ⧸ M) < ℵ₀)
    rw [ht] at h1 ⊢
    have : t + 1 = d := by exact_mod_cast h1
    congr 1
    omega
  have hfinM := Ideal.finite_minimalPrimes_of_isNoetherianRing (T 0)
    (Q'.under (T 0) ⊔ Ideal.span {w0})
  set F : Finset (Ideal (T 0)) := insert (Q'.under (T 0)) hfinM.toFinset
  obtain ⟨g0, hg0Qh, hg0F⟩ : ∃ g ∈ Qh.under (T 0), ∀ P ∈ F, g ∉ P := by
    by_contra hcon
    push Not at hcon
    have hsub : ((Qh.under (T 0) : Set (T 0))) ⊆ ⋃ i ∈ (F : Set (Ideal (T 0))), (id i : Set (T 0)) := by
      intro y hy
      obtain ⟨P, hPF, hyP⟩ := hcon y hy
      exact Set.mem_biUnion hPF hyP
    have hprime : ∀ i ∈ F, i ≠ ⊥ → i ≠ ⊥ → (id i).IsPrime := by
      intro i hi _ _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Ideal.IsPrime.under _ _
      · exact ((Set.Finite.mem_toFinset _).1 hi).1.1
    obtain ⟨P, hPF, hQhP⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥ hprime).1 hsub
    rcases Finset.mem_insert.1 hPF with rfl | hP
    · exact haQ' (hQhP (show a0 ∈ Qh.under (T 0) from haQh))
    · have hPmin := (Set.Finite.mem_toFinset _).1 hP
      have : P.IsPrime := hPmin.1.1
      have h1 := TrdegQuotient.trdeg_quotient_le_of_le (k := k) (J := P) hQhP
      rw [hMw P hPmin, hlevel, he] at h1
      have : d - 1 ≤ e := by exact_mod_cast h1
      omega
  have hg0Q' : (g0 : A) ∉ Q' := hg0F _ (Finset.mem_insert_self _ _)
  -- the inverse system
  let gm : ∀ m, T m := fun m => ⟨g0.val, hTmono (Nat.zero_le m) g0.property⟩
  let I : ∀ m, Ideal (T m) := fun m => Q'.under (T m) ⊔ Ideal.span {gm m}
  have hgm : ∀ m, gm m ∉ Q'.under (T m) := fun m => hg0Q'
  have hY : ∀ m, ∀ L ∈ (I m).minimalPrimes, trdeg k (T m ⧸ L) = ((d - 1 : ℕ) : Cardinal) := by
    intro m L hL
    have h1 := AffineTrdegStep.trdeg_quotient_add_one_eq_of_mem_minimalPrimes (k := k) (hgm m) hL
    rw [hlevel, hd] at h1
    obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1
      ((le_self_add.trans h1.le).trans_lt (Cardinal.natCast_lt_aleph0) :
        trdeg k (T m ⧸ L) < ℵ₀)
    rw [ht] at h1 ⊢
    have : t + 1 = d := by exact_mod_cast h1
    congr 1
    omega
  let Ys : ∀ m, Set (Ideal (T m)) := fun m => {L | L ∈ (I m).minimalPrimes ∧ L ≤ Qh.under (T m)}
  have hIQh : ∀ m, I m ≤ Qh.under (T m) := fun m => sup_le (fun y hy => hle hy)
    ((Ideal.span_singleton_le_iff_mem _).2 (show (g0 : A) ∈ Qh from hg0Qh))
  have hYfin : ∀ m, Finite (Ys m) := fun m =>
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing (T m) (I m)).subset
      (by intro _ hL; exact hL.1)).to_subtype
  have hYne : ∀ m, Nonempty (Ys m) := fun m => by
    obtain ⟨L, hL, hLle⟩ := Ideal.exists_minimalPrimes_le (hIQh m)
    exact ⟨⟨L, hL, hLle⟩⟩
  have hstep : ∀ m, T m ≤ T (m + 1) := fun m => hTmono (Nat.le_succ m)
  let f : ∀ m, Ys (m + 1) → Ys m := fun m L =>
    ⟨L.val.comap (lvl T (hstep m)), by
      have hLp : L.val.IsPrime := L.property.1.1.1
      refine ⟨mem_minimalPrimes_of_trdeg_eq (e := d - 1) ?_ (hY m) ?_, ?_⟩
      · refine sup_le (fun y hy => L.property.1.1.2 (Ideal.mem_sup_left hy)) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact L.property.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      · rw [trdeg_comap_lvl_eq hT]
        exact hY (m + 1) L.val L.property.1
      · intro y hy
        exact L.property.2 hy⟩
  obtain ⟨x, hx⟩ := exists_compatible_seq (X := fun m => Ys m) f
  -- compatibility across all levels
  have hcomp : ∀ m j (y : T m), y ∈ (x m).val ↔
      (⟨y.val, hTmono (Nat.le_add_right m j) y.property⟩ : T (m + j)) ∈ (x (m + j)).val := by
    intro m j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [ih y, ← congrArg Subtype.val (hx (m + j))]
      rfl
  have hcomp' : ∀ m M (hmM : m ≤ M) (y : A) (hy : y ∈ T m),
      (⟨y, hy⟩ : T m) ∈ (x m).val ↔ (⟨y, hTmono hmM hy⟩ : T M) ∈ (x M).val := by
    intro m M hmM y hy
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmM
    exact hcomp m j ⟨y, hy⟩
  have hiff : ∀ m m' (y : A) (hy : y ∈ T m) (hy' : y ∈ T m'),
      (⟨y, hy⟩ : T m) ∈ (x m).val ↔ (⟨y, hy'⟩ : T m') ∈ (x m').val := by
    intro m m' y hy hy'
    rw [hcomp' m (max m m') (le_max_left _ _), hcomp' m' (max m m') (le_max_right _ _)]
  have hxprime : ∀ m, (x m).val.IsPrime := fun m => (x m).property.1.1.1
  -- the glued ideal
  let Lid : Ideal A :=
    { carrier := {y | ∃ m, ∃ h : y ∈ T m, (⟨y, h⟩ : T m) ∈ (x m).val}
      zero_mem' := ⟨0, (T 0).zero_mem, (x 0).val.zero_mem⟩
      add_mem' := by
        rintro y z ⟨m, hm, hym⟩ ⟨m', hm', hzm'⟩
        set M := max m m'
        have hyM : y ∈ T M := hTmono (le_max_left _ _) hm
        have hzM : z ∈ T M := hTmono (le_max_right _ _) hm'
        refine ⟨M, (T M).add_mem hyM hzM, ?_⟩
        have h1 := (hiff m M y hm hyM).1 hym
        have h2 := (hiff m' M z hm' hzM).1 hzm'
        exact (x M).val.add_mem h1 h2
      smul_mem' := by
        rintro c y ⟨m, hm, hym⟩
        obtain ⟨m', hm'⟩ := hT.exhaust c
        set M := max m m'
        have hyM : y ∈ T M := hTmono (le_max_left _ _) hm
        have hcM : c ∈ T M := hTmono (le_max_right _ _) hm'
        refine ⟨M, (T M).mul_mem hcM hyM, ?_⟩
        have h1 := (hiff m M y hm hyM).1 hym
        exact (x M).val.mul_mem_left (⟨c, hcM⟩ : T M) h1 }
  have hLmem : ∀ m (y : A) (hy : y ∈ T m), y ∈ Lid ↔ (⟨y, hy⟩ : T m) ∈ (x m).val := by
    intro m y hy
    constructor
    · rintro ⟨m', hm', h⟩
      exact (hiff m' m y hm' hy).1 h
    · intro h
      exact ⟨m, hy, h⟩
  have hLunder : ∀ m, Lid.under (T m) = (x m).val := by
    intro m
    ext y
    exact hLmem m y.val y.property
  have hLprime : Lid.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have : (1 : A) ∈ Lid := htop ▸ Submodule.mem_top
      rw [hLmem 0 1 (T 0).one_mem] at this
      exact (hxprime 0).ne_top ((Ideal.eq_top_iff_one _).2 this)
    · intro y z hyz
      obtain ⟨m, hm⟩ := hT.exhaust y
      obtain ⟨m', hm'⟩ := hT.exhaust z
      set M := max m m'
      have hyM : y ∈ T M := hTmono (le_max_left _ _) hm
      have hzM : z ∈ T M := hTmono (le_max_right _ _) hm'
      rw [hLmem M _ ((T M).mul_mem hyM hzM)] at hyz
      rw [hLmem M y hyM, hLmem M z hzM]
      exact (hxprime M).mem_or_mem (show (⟨y, hyM⟩ * ⟨z, hzM⟩ : T M) ∈ (x M).val from hyz)
  have hg0L : (g0 : A) ∈ Lid := by
    rw [hLmem 0 _ g0.property]
    exact (x 0).property.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  refine ⟨Lid, hLprime, lt_of_le_of_ne ?_ ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨m, hm⟩ := hT.exhaust y
    rw [hLmem m y hm]
    exact (x m).property.1.1.2 (Ideal.mem_sup_left (show (⟨y, hm⟩ : T m) ∈ Q'.under (T m) from hy))
  · intro hEq
    exact hg0Q' (hEq ▸ hg0L)
  · intro y hy
    obtain ⟨m, hm⟩ := hT.exhaust y
    rw [hLmem m y hm] at hy
    exact (x m).property.2 hy
  · intro hwL
    rw [hLmem 0 w hwN0] at hwL
    -- `x 0` contains `Q' + (w)`, hence equals a minimal prime of it, which avoids `g0`
    have hle0 : Q'.under (T 0) ⊔ Ideal.span {w0} ≤ (x 0).val := by
      refine sup_le (fun y hy => (x 0).property.1.1.2 (Ideal.mem_sup_left hy)) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      exact hwL
    have hmin := mem_minimalPrimes_of_trdeg_eq (k := k) (L := (x 0).val) (e := d - 1) hle0 hMw
      (hY 0 _ (x 0).property.1)
    apply hg0F (x 0).val (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hmin))
    exact (x 0).property.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  · rw [← hlevel 0 Lid, hLunder 0, hY 0 _ (x 0).property.1, hd]
    norm_cast
    omega

end DartLean.R_124
