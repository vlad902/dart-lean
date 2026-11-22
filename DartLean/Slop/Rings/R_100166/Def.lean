module

public import DartLean.Slop.Rings.R_100166.AtomicClosureComaximal
public import DartLean.Slop.PowerSeries.PowerSeriesCoprimeSplit
public import DartLean.Slop.RingProperties.P_124.Def
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! # An atomic domain whose power series ring is not atomic

M. Roitman, *On the atomic property for power series rings*, J. Pure Appl. Algebra **145** (2000)
309–319, shows that atomicity does not ascend from `A` to `A⟦X⟧`.  The witness here is *not*
Roitman's (his paper was not available); it is a short new argument built on the atomic-closure
machinery already formalized for `RING_000210`.

* **Power series side** (`PowerSeriesCoprimeSplit.not_exists_irreducible_prod_C_add_X`): if
  `C a + X = f₁ ⋯ fₙ` with the `fᵢ` irreducible, then the constant terms `cᵢ = fᵢ(0)` multiply to
  `a`, each `cᵢ` is comaximal with its cofactor (read off the `X`-coefficient), and no `cᵢ` is a
  product of two comaximal nonunits (a Hensel-type lifting would split `fᵢ`).
* **Base ring** `T = K[x^{1/2^∞}] = ⋃ₙ K[x^{1/2ⁿ}]` (`char K ≠ 2`) and `a = x - 1`: every nonzero
  `t ∈ T` vanishing at `x = 1` splits comaximally, `(x^{1/2ⁿ} - 1)^k g = (x^{1/2ⁿ⁺¹} - 1)^k ·
  ((x^{1/2ⁿ⁺¹} + 1)^k g)`, and one of the `cᵢ` must vanish at `x = 1`.
* **Atomic closure** `A = 𝒜^∞(T)` (Roitman 1993, §3) is atomic, and comaximal factorizations of
  elements of `T` in `A` already live in `T` (`Roitman.exists_isCoprime_of_atomicClosure`, a
  Laurent-degree argument).  So `C (x - 1) + X ∈ A⟦X⟧` is a nonzero nonunit with no factorization
  into irreducibles.
-/

namespace DartLean
namespace R_100166

open Polynomial

universe u

variable (K : Type u) [Field K]

/-- `p(y) ↦ p(y²)`: the inclusion `K[x^{1/2ⁿ}] ⊆ K[x^{1/2ⁿ⁺¹}]`. -/
noncomputable def sq (_ : ℕ) : K[X] →+* K[X] := (expand K 2).toRingHom

theorem sq_apply (n : ℕ) (p : K[X]) : sq K n p = expand K 2 p := rfl

theorem sq_injective (n : ℕ) : Function.Injective (sq K n) := expand_injective (by norm_num)

/-- The composite inclusions of the tower. -/
noncomputable def tmap (i j : ℕ) (h : i ≤ j) : K[X] →+* K[X] :=
  BlockDoubling.tower (A := fun _ : ℕ ↦ K[X]) (sq K) i j h

instance tmapDirectedSystem : DirectedSystem (fun _ : ℕ ↦ K[X]) (fun i j h ↦ tmap K i j h) :=
  BlockDoubling.towerDirectedSystem _

theorem tmap_injective (i j : ℕ) (h : i ≤ j) : Function.Injective (tmap K i j h) :=
  BlockDoubling.tower_injective _ (sq_injective K) i j h

theorem tmap_succ (i : ℕ) : tmap K i (i + 1) (Nat.le_succ i) = sq K i := by
  rw [tmap, BlockDoubling.tower_succ _ i i le_rfl, BlockDoubling.tower_self]
  rfl

theorem eval_one_tmap (i j : ℕ) (h : i ≤ j) (p : K[X]) : (tmap K i j h p).eval 1 = p.eval 1 := by
  induction j, h using Nat.le_induction with
  | base => rw [tmap, BlockDoubling.tower_self]; rfl
  | succ j hj ih =>
    rw [tmap, BlockDoubling.tower_succ _ i j hj, RingHom.comp_apply, ← tmap, sq_apply,
      expand_eval, one_pow, ih]

theorem isUnit_of_isUnit_tmap (i j : ℕ) (h : i ≤ j) {p : K[X]} (hu : IsUnit (tmap K i j h p)) :
    IsUnit p := by
  induction j, h using Nat.le_induction with
  | base => rw [tmap, BlockDoubling.tower_self] at hu; exact hu
  | succ j hj ih =>
    rw [tmap, BlockDoubling.tower_succ _ i j hj, RingHom.comp_apply, ← tmap, sq_apply] at hu
    refine ih ?_
    obtain ⟨r, hr, hre⟩ := Polynomial.isUnit_iff.mp hu
    have : tmap K i j hj p = C r := expand_injective (n := 2) (by norm_num) (by
      rw [expand_C, hre])
    rw [this]
    exact hr.map C

/-- `T = K[x^{1/2^∞}]`, the union of the tower `K[y] ⊆ K[y^{1/2}] ⊆ ⋯`. -/
def T : Type u := Ring.DirectLimit (fun _ : ℕ ↦ K[X]) (fun i j h ↦ tmap K i j h)

noncomputable instance : CommRing (T K) :=
  inferInstanceAs (CommRing (Ring.DirectLimit (fun _ : ℕ ↦ K[X]) (fun i j h ↦ tmap K i j h)))

/-- The stage map `K[x^{1/2ⁿ}] → T`. -/
noncomputable def of (n : ℕ) : K[X] →+* T K :=
  Ring.DirectLimit.of (fun _ : ℕ ↦ K[X]) (fun i j h ↦ tmap K i j h) n

theorem of_tmap (i j : ℕ) (h : i ≤ j) (p : K[X]) : of K j (tmap K i j h p) = of K i p :=
  Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ K[X]) (f := fun i j h ↦ tmap K i j h) h p

theorem of_injective (n : ℕ) : Function.Injective (of K n) :=
  Ring.DirectLimit.of_injective (f' := fun i j h ↦ tmap K i j h) (tmap_injective K) n

theorem exists_of (t : T K) : ∃ (n : ℕ) (p : K[X]), of K n p = t :=
  Ring.DirectLimit.exists_of t

theorem exists_of₂ (x y : T K) : ∃ (n : ℕ) (p q : K[X]), of K n p = x ∧ of K n q = y := by
  obtain ⟨i, p, rfl⟩ := exists_of K x
  obtain ⟨j, q, rfl⟩ := exists_of K y
  exact ⟨max i j, tmap K i _ (le_max_left i j) p, tmap K j _ (le_max_right i j) q,
    of_tmap .., of_tmap ..⟩

instance : Nontrivial (T K) := (of_injective K 0).nontrivial

instance : IsDomain (T K) := by
  have hzero : ∀ {x y : T K}, x * y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    obtain ⟨n, p, q, rfl, rfl⟩ := exists_of₂ K x y
    rw [← map_mul] at hxy
    have : p * q = 0 := of_injective K n (by rw [hxy, map_zero])
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by rw [h, map_zero])
    · exact Or.inr (by rw [h, map_zero])
  have : NoZeroDivisors (T K) := ⟨hzero⟩
  exact NoZeroDivisors.to_isDomain _

/-- Evaluation at `x = 1`. -/
noncomputable def ev : T K →+* K :=
  Ring.DirectLimit.lift (fun _ : ℕ ↦ K[X]) (fun i j h ↦ tmap K i j h) K
    (fun _ ↦ evalRingHom 1) (fun i j h p ↦ eval_one_tmap K i j h p)

theorem ev_of (n : ℕ) (p : K[X]) : ev K (of K n p) = p.eval 1 :=
  Ring.DirectLimit.lift_of ..

theorem isUnit_of_isUnit_of {n : ℕ} {p : K[X]} (hu : IsUnit (of K n p)) : IsUnit p := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨j, q, rfl⟩ := exists_of K w
  set k := max n j
  have h1 : tmap K n k (le_max_left n j) p * tmap K j k (le_max_right n j) q = 1 := by
    refine of_injective K k ?_
    rw [map_mul, of_tmap, of_tmap, hw, map_one]
  exact isUnit_of_isUnit_tmap K n k _ (IsUnit.of_mul_eq_one _ h1)

/-- **Every nonzero element of `T` vanishing at `x = 1` is a product of two comaximal
nonunits.** -/
theorem exists_split (h2 : (2 : K) ≠ 0) {t : T K} (ht : t ≠ 0) (hev : ev K t = 0) :
    ∃ u v : T K, t = u * v ∧ IsCoprime u v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
  obtain ⟨n, p, rfl⟩ := exists_of K t
  have hp : p ≠ 0 := by rintro rfl; exact ht (map_zero _)
  rw [ev_of] at hev
  obtain ⟨g, hpg, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1
  set k := rootMultiplicity 1 p with hk
  have hk0 : 0 < k := (rootMultiplicity_pos hp).mpr hev
  have hg0 : g ≠ 0 := by rintro rfl; exact hndvd (dvd_zero _)
  have hg1 : g.eval 1 ≠ 0 := fun h ↦ hndvd (dvd_iff_isRoot.mpr h)
  set h : K[X] := (X + C 1) ^ k * expand K 2 g with hh
  have hsplit : sq K n p = (X - C 1) ^ k * h := by
    rw [sq_apply, hpg, map_mul, map_pow, map_sub, expand_X, expand_C, hh]
    have : (X ^ 2 - C 1 : K[X]) = (X - C 1) * (X + C 1) := by
      rw [show (C 1 : K[X]) = 1 from map_one C]; ring
    rw [this, mul_pow]
    ring
  have heval : h.eval 1 ≠ 0 := by
    rw [hh, eval_mul, eval_pow, eval_add, eval_X, eval_C, expand_eval, one_pow]
    exact mul_ne_zero (pow_ne_zero _ (by rw [show (1 : K) + 1 = 2 by norm_num]; exact h2)) hg1
  have hcop : IsCoprime ((X - C 1) ^ k) h :=
    IsCoprime.pow_left ((irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd.mpr
      fun hd ↦ heval (dvd_iff_isRoot.mp hd))
  refine ⟨of K (n + 1) ((X - C 1) ^ k), of K (n + 1) h, ?_, hcop.map _, ?_, ?_⟩
  · rw [← map_mul, ← hsplit, ← tmap_succ, of_tmap]
  · intro hu
    have := hu.map (ev K)
    rw [ev_of, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hk0.ne'] at this
    exact not_isUnit_zero this
  · intro hu
    have hdeg := natDegree_eq_zero_of_isUnit (isUnit_of_isUnit_of K hu)
    rw [hh, natDegree_mul (pow_ne_zero _ (X_add_C_ne_zero 1)) (by
        rwa [Ne, ← map_zero (expand K 2), (expand_injective (by norm_num)).eq_iff]),
      natDegree_pow, natDegree_X_add_C] at hdeg
    omega

/-! ## The witness -/

/-- `A = 𝒜^∞(T)`, Roitman's atomic closure of `T = K[x^{1/2^∞}]`. -/
abbrev A : Type u := Roitman.AtomicClosure (T K)

/-- The element `x - 1 ∈ T`. -/
noncomputable def a : T K := of K 0 (X - C 1)

theorem ev_a : ev K (a K) = 0 := by
  rw [a, ev_of, eval_sub, eval_X, eval_C, sub_self]

theorem a_ne_zero : a K ≠ 0 := fun h ↦ X_sub_C_ne_zero (1 : K) (of_injective K 0 (by
  rw [map_zero]; exact h))

theorem a_not_isUnit : ¬ IsUnit (a K) := fun h ↦ by
  have := h.map (ev K)
  rw [ev_a] at this
  exact not_isUnit_zero this

theorem exists_list_map_eq {α β : Type*} (f : α → β) :
    ∀ M : List β, (∀ c ∈ M, ∃ t, f t = c) → ∃ N : List α, N.map f = M
  | [], _ => ⟨[], rfl⟩
  | c :: M, h => by
    obtain ⟨t, ht⟩ := h c List.mem_cons_self
    obtain ⟨N, hN⟩ := exists_list_map_eq f M fun x hx ↦ h x (List.mem_cons_of_mem c hx)
    exact ⟨t :: N, by rw [List.map_cons, ht, hN]⟩

/-- `𝒜^∞(T)` is an atomic domain (Roitman 1993, Theorem 3.3(5)). -/
theorem P_124_A : P_124 (A K) :=
  ⟨inferInstance, inferInstance, Roitman.atomicClosure_atomic (T K)⟩

/-- `C (x - 1) + X ∈ 𝒜^∞(T)⟦X⟧` has no factorization into irreducibles. -/
theorem not_exists_factorization (h2 : (2 : K) ≠ 0) :
    ¬ ∃ L : List (PowerSeries (A K)), (∀ f ∈ L, Irreducible f) ∧
      L.prod = PowerSeries.C (Roitman.toAtomicClosure (T K) (a K)) + PowerSeries.X := by
  set ι := Roitman.toAtomicClosure (T K)
  refine PowerSeriesCoprimeSplit.not_exists_irreducible_prod_C_add_X fun M hM hcop ↦ ?_
  have hlift : ∀ c ∈ M, ∃ t : T K, ι t = c := fun c hc ↦ by
    obtain ⟨w, hw, hcw⟩ := hcop c hc
    obtain ⟨d', -, hd', -, -⟩ :=
      Roitman.exists_isCoprime_of_atomicClosure (T K) (a_ne_zero K) hw hcw
    exact ⟨d', hd'⟩
  obtain ⟨N, rfl⟩ := exists_list_map_eq ι M hlift
  have hN : N.prod = a K :=
    Roitman.toAtomicClosure_injective (T K) (by rw [map_list_prod, hM])
  have hev : (N.map (ev K)).prod = 0 := by rw [← map_list_prod, hN, ev_a]
  obtain ⟨t, htN, htev⟩ : ∃ t ∈ N, ev K t = 0 := by
    obtain ⟨t, htN, ht⟩ := List.mem_map.mp ((List.prod_eq_zero_iff).mp hev)
    exact ⟨t, htN, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact a_ne_zero K (by rw [← hN]; exact List.prod_eq_zero htN)
  obtain ⟨u, v, rfl, huv, hu, hv⟩ := exists_split K h2 ht0 htev
  refine ⟨ι (u * v), List.mem_map_of_mem htN, ι u, ι v, map_mul .., huv.map ι, ?_, ?_⟩
  · rwa [Roitman.isUnit_toAtomicClosure_iff]
  · rwa [Roitman.isUnit_toAtomicClosure_iff]

/-- **`𝒜^∞(K[x^{1/2^∞}])⟦X⟧` is not atomic** (`char K ≠ 2`). -/
theorem not_P_124_powerSeries_A (h2 : (2 : K) ≠ 0) : ¬ P_124 (PowerSeries (A K)) := by
  rintro ⟨_hc, _hd, hatomic⟩
  set ι := Roitman.toAtomicClosure (T K)
  have hne : (PowerSeries.C (ι (a K)) + PowerSeries.X : PowerSeries (A K)) ≠ 0 := fun h ↦ by
    have := congrArg (PowerSeries.coeff 1) h
    simp at this
  have hnu : ¬ IsUnit (PowerSeries.C (ι (a K)) + PowerSeries.X : PowerSeries (A K)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero, Roitman.isUnit_toAtomicClosure_iff]
    exact a_not_isUnit K
  exact not_exists_factorization K h2 (hatomic _ hne hnu)

end R_100166

end DartLean
