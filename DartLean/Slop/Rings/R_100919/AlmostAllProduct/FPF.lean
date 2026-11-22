module

public import DartLean.Slop.Rings.R_100919.AlmostAllProduct.Basic
public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # FPF for sequences almost all in a uniformly simple order

Let `S` be a division ring and `T ⊆ S` a subring such that

* (**denominators**) every finite family `q₁, …, q_m` in `S` has a common right denominator:
  some `d ≠ 0` with `qᵢ d ∈ T` for all `i`;
* (**uniform simplicity**) there is `K` such that every `c ≠ 0` in `T` satisfies
  `1 = Σ_{l<K} u_l c v_l` with `u_l, v_l ∈ T`.

Then `R = ring T = {x ∈ ∏_ℕ S : xₙ ∈ T for almost all n}` is **left FPF** (`P_79_ring`). The
mirror (`P_79_right_ring`) uses left denominators and gives right FPF.

This is the argument of D. Herbera, P. Menal, *On rings whose finitely generated faithful
modules are generators*, J. Algebra **122** (1989) 425–438, Thm 1.1 (Kobayashi's criterion) and
Prop. 1.5, specialized so that no maximal quotient ring, flatness or singular submodule is needed:

1. Let `M = Σ R mᵢ` (`i < k`) be faithful. For each `n`, `e_n M` is a left `S`-vector space of
   dimension `≤ k` (`S` acting through `single n`), so there are `k` additive maps
   `ψ_{n,j} : M → S` with `ψ_{n,j}(a x) = aₙ ψ_{n,j}(x)` and no common zero on `e_n M`
   (`exists_functionals`).
2. Clearing denominators coordinatewise, `Φ_j(x)ₙ = ψ_{n,j}(x) dₙ` defines `R`-linear maps
   `Φ_j : M → R` (`Phi`).
3. By faithfulness (`e_n M ≠ 0`), at every coordinate some `Φ_j(mᵢ)` is nonzero.
4. Gluing with indicator idempotents gives `a = Σ εᵢⱼ Φ_j(mᵢ)` with all entries nonzero, and
   uniform simplicity gives `1 = Σ_l u_l a v_l` with `u_l, v_l ∈ R` (`exists_sum_mul_mul_eq_one`).
   So `1` is in the trace ideal of `M`, and `M` is a generator. -/

namespace DartLean

namespace R_100919

universe u v

open Submodule

variable {S : Type u} [DivisionRing S] {T : Subring S}

/-! ### Step 4: the ring-theoretic part -/

/-- If every entry of `a ∈ ring T` is nonzero, then `1 = Σ_l u_l a v_l` with `u_l, v_l ∈ ring T`. -/
theorem exists_sum_mul_mul_eq_one {K : ℕ}
    (hK : ∀ c ∈ T, c ≠ 0 → ∃ u w : Fin K → S, (∀ l, u l ∈ T) ∧ (∀ l, w l ∈ T) ∧
      ∑ l, u l * c * w l = 1)
    {a : ring T} (ha : ∀ n, (a : ℕ → S) n ≠ 0) :
    ∃ u w : Fin K → ring T, ∑ l, u l * a * w l = 1 := by
  have hn : ∀ n, ∃ uw : (Fin K → S) × (Fin K → S),
      ((a : ℕ → S) n ∈ T → (∀ l, uw.1 l ∈ T) ∧ (∀ l, uw.2 l ∈ T)) ∧
        ∑ l, uw.1 l * (a : ℕ → S) n * uw.2 l = 1 := by
    intro n
    by_cases hT : (a : ℕ → S) n ∈ T
    · obtain ⟨u, w, hu, hw, h⟩ := hK _ hT (ha n)
      exact ⟨(u, w), fun _ => ⟨hu, hw⟩, h⟩
    · obtain ⟨u, w, -, -, h⟩ := hK 1 T.one_mem one_ne_zero
      refine ⟨(fun l => u l * ((a : ℕ → S) n)⁻¹, w), fun h' => absurd h' hT, ?_⟩
      simp only [mul_one] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc (u l), inv_mul_cancel₀ (ha n), mul_one]
  choose uw huwT huw using hn
  have hmem : ∀ (f : ℕ → Fin K → S), (∀ n, (a : ℕ → S) n ∈ T → ∀ l, f n l ∈ T) →
      ∀ l, (fun n => f n l) ∈ ring T :=
    fun f hf l => mem_ring_of_subset a.property fun n hn => hf n hn l
  refine ⟨fun l => ⟨fun n => (uw n).1 l, hmem (fun n => (uw n).1) (fun n h => (huwT n h).1) l⟩,
    fun l => ⟨fun n => (uw n).2 l, hmem (fun n => (uw n).2) (fun n h => (huwT n h).2) l⟩, ?_⟩
  ext n
  rw [coe_sum]
  exact huw n

/-- Gluing finitely many elements that jointly cover every coordinate. -/
theorem exists_glue {ι : Type v} [Fintype ι] (x : ι → ring T)
    (hx : ∀ n, ∃ i, (x i : ℕ → S) n ≠ 0) :
    ∃ ε : ι → ring T, ∀ n, ((∑ i, ε i * x i : ring T) : ℕ → S) n ≠ 0 := by
  classical
  choose p hp using hx
  refine ⟨fun i => ind {n | p n = i}, fun n => ?_⟩
  rw [coe_sum, Finset.sum_eq_single (p n)]
  · change (ind (T := T) {m | p m = p n} : ℕ → S) n * (x (p n) : ℕ → S) n ≠ 0
    rw [ind_apply]
    split_ifs with h
    · rw [one_mul]; exact hp n
    · exact absurd rfl h
  · intro i _ hi
    change (ind (T := T) {m | p m = i} : ℕ → S) n * (x i : ℕ → S) n = 0
    rw [ind_apply]
    split_ifs with h
    · exact absurd h.symm hi
    · rw [zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Step 1: the vector spaces `e_n M` -/

section Fix

variable {M : Type v} [AddCommGroup M] [Module (ring T) M]

variable (T M) in
/-- `e_n M = {v : e_n v = v}`. -/
def fix (n : ℕ) : AddSubgroup M where
  carrier := {v | e T n • v = v}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, hx]

theorem mem_fix {n : ℕ} {v : M} : v ∈ fix T M n ↔ e T n • v = v := Iff.rfl

theorem single_smul_mem_fix (n : ℕ) (d : S) (v : M) : single T n d • v ∈ fix T M n := by
  rw [mem_fix, ← mul_smul, e_mul_single]

theorem e_smul_mem_fix (n : ℕ) (v : M) : e T n • v ∈ fix T M n :=
  single_smul_mem_fix n 1 v

variable (T M) in
/-- The action of `S` on `e_n M`: `d` acts as `single n d`. -/
@[instance_reducible]
def fixSMul (n : ℕ) : SMul S (fix T M n) :=
  ⟨fun d v => ⟨single T n d • v.val, single_smul_mem_fix (T := T) (M := M) n d v.val⟩⟩

variable (T M) in
/-- `e_n M` is a left `S`-vector space, `d` acting as `single n d`. -/
@[instance_reducible]
def fixModule (n : ℕ) : Module S (fix T M n) :=
  letI := fixSMul T M n
  { one_smul := fun v => Subtype.ext (show e T n • (v : M) = v from v.property)
    mul_smul := fun d d' v => Subtype.ext (show
      single T n (d * d') • (v : M) = single T n d • single T n d' • (v : M) by
        rw [← mul_smul, single_mul_single])
    smul_zero := fun d => Subtype.ext (smul_zero (single T n d))
    smul_add := fun d v w => Subtype.ext (smul_add (single T n d) (v : M) w)
    add_smul := fun d d' v => Subtype.ext (show
      single T n (d + d') • (v : M) = single T n d • (v : M) + single T n d' • (v : M) by
        rw [single_add, add_smul])
    zero_smul := fun v => Subtype.ext (show single T n 0 • (v : M) = 0 by
        rw [single_zero, zero_smul]) }

theorem fixModule_smul_coe (n : ℕ) (d : S) (v : fix T M n) :
    ((letI := fixModule T M n; d • v : fix T M n) : M) = single T n d • (v : M) := rfl

variable (T M) in
/-- `x ↦ e_n x`, as an additive map `M → e_n M`. -/
def toFix (n : ℕ) : M →+ fix T M n where
  toFun x := ⟨e T n • x, e_smul_mem_fix n x⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ x y)

theorem toFix_coe (n : ℕ) (x : M) : (toFix T M n x : M) = e T n • x := rfl

theorem toFix_smul (n : ℕ) (a : ring T) (x : M) :
    toFix T M n (a • x) = (letI := fixModule T M n; ((a : ℕ → S) n) • toFix T M n x) := by
  apply Subtype.ext
  rw [fixModule_smul_coe, toFix_coe, toFix_coe, ← mul_smul, ← mul_smul, e_mul, single_mul_e]

/-- **Step 1.** For a module `M` spanned by `m₀, …, m_{k-1}`, at each coordinate `n` there are
`k` additive maps `ψ_j : M → S` with `ψ_j (a x) = aₙ ψ_j x` whose common kernel is
`{x : e_n x = 0}`. -/
theorem exists_functionals (n : ℕ) {k : ℕ} (m : Fin k → M)
    (hm : span (ring T) (Set.range m) = ⊤) :
    ∃ ψ : Fin k → M →+ S, (∀ j (a : ring T) x, ψ j (a • x) = (a : ℕ → S) n * ψ j x) ∧
      ∀ x, (∀ j, ψ j x = 0) → e T n • x = 0 := by
  classical
  let _ := fixModule T M n
  let w : Fin k → fix T M n := fun i => toFix T M n (m i)
  have hspan : span S (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    have hv : (v : M) ∈ span (ring T) (Set.range m) := hm ▸ trivial
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (ring T)).mp hv
    have hv' : v = ∑ i, ((c i : ℕ → S) n) • w i := by
      apply Subtype.ext
      rw [show ((∑ i, ((c i : ℕ → S) n) • w i : fix T M n) : M) =
          ∑ i, ((((c i : ℕ → S) n) • w i : fix T M n) : M) from
        map_sum (fix T M n).subtype _ _]
      conv_lhs => rw [← (mem_fix.mp v.property), ← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fixModule_smul_coe, toFix_coe, ← mul_smul, ← mul_smul, e_mul, single_mul_e]
    rw [hv']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have : Module.Finite S (fix T M n) :=
    ⟨⟨Finset.univ.image w, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspan]⟩⟩
  have hd : Module.finrank S (fix T M n) ≤ k := by
    have := finrank_range_le_card (R := S) w
    rwa [Set.finrank, hspan, finrank_top, Fintype.card_fin] at this
  let b := Module.finBasis S (fix T M n)
  refine ⟨fun j => if h : (j : ℕ) < Module.finrank S (fix T M n) then
      ((b.coord ⟨j, h⟩).toAddMonoidHom).comp (toFix T M n) else 0, ?_, ?_⟩
  · intro j a x
    by_cases h : (j : ℕ) < Module.finrank S (fix T M n)
    · simp only [h, dite_true, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, toFix_smul, map_smul, smul_eq_mul]
    · simp [h]
  · intro x hx
    have hrepr : b.repr (toFix T M n x) = 0 := by
      ext i
      have := hx ⟨i, i.isLt.trans_le hd⟩
      simp only [i.isLt, dite_true, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply] at this
      simpa using this
    have h0 : toFix T M n x = 0 := b.repr.map_eq_zero_iff.mp hrepr
    exact congrArg Subtype.val h0

end Fix

/-! ### Steps 2–4: left FPF -/

/-- **`ring T` is left FPF** when `T` has common right denominators in `S` and is uniformly
simple. -/
theorem P_79_ring
    (hden : ∀ (m : ℕ) (q : Fin m → S), ∃ d : S, d ≠ 0 ∧ ∀ i, q i * d ∈ T)
    (hK : ∃ K : ℕ, ∀ c ∈ T, c ≠ 0 → ∃ u w : Fin K → S, (∀ l, u l ∈ T) ∧ (∀ l, w l ∈ T) ∧
      ∑ l, u l * c * w l = 1) :
    P_79.toPred (ring T) := by
  intro M _ _ hfin hfaith
  obtain ⟨K, hK⟩ := hK
  obtain ⟨k, m, hm⟩ := Module.Finite.exists_fin (R := ring T) (M := M)
  -- Step 1.
  choose ψ hψ hψker using fun n => exists_functionals (T := T) n m hm
  -- Step 2: clear denominators.
  choose d hd0 hdT using fun n => hden (k * k)
    (fun p => ψ n (finProdFinEquiv.symm p).2 (m (finProdFinEquiv.symm p).1))
  have hdT' : ∀ n i j, ψ n j (m i) * d n ∈ T := by
    intro n i j
    simpa using hdT n (finProdFinEquiv (i, j))
  let Φ : Fin k → M → ℕ → S := fun j x n => ψ n j x * d n
  have hΦsmul : ∀ j (a : ring T) x, Φ j (a • x) = (a : ℕ → S) * Φ j x := by
    intro j a x
    funext n
    simp only [Φ, hψ, Pi.mul_apply, mul_assoc]
  have hΦadd : ∀ j x y, Φ j (x + y) = Φ j x + Φ j y := by
    intro j x y
    funext n
    simp only [Φ, map_add, add_mul, Pi.add_apply]
  have hΦmem : ∀ j x, Φ j x ∈ ring T := by
    intro j x
    let N : Submodule (ring T) M :=
      { carrier := {x | Φ j x ∈ ring T}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, hΦadd] at *
          exact (ring T).add_mem hx hy
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, Φ, map_zero, zero_mul]
          exact (ring T).zero_mem
        smul_mem' := fun a x hx => by
          simp only [Set.mem_ofPred_eq, hΦsmul] at *
          exact (ring T).mul_mem a.property hx }
    have hle : span (ring T) (Set.range m) ≤ N := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact mem_ring_of_forall fun n => hdT' n i j
    exact (hm ▸ hle) (Submodule.mem_top (x := x))
  let Φl : Fin k → M →ₗ[ring T] ring T := fun j =>
    { toFun := fun x => ⟨Φ j x, hΦmem j x⟩
      map_add' := fun x y => Subtype.ext (hΦadd j x y)
      map_smul' := fun a x => Subtype.ext (hΦsmul j a x) }
  -- Step 3: the `Φ_j(mᵢ)` cover every coordinate.
  have hcover : ∀ n, ∃ p : Fin k × Fin k, ((Φl p.2 (m p.1) : ring T) : ℕ → S) n ≠ 0 := by
    intro n
    by_contra hall
    push Not at hall
    have hzero : ∀ i, e T n • m i = 0 := by
      intro i
      refine hψker n (m i) fun j => ?_
      have := hall (i, j)
      exact (mul_eq_zero.mp this).resolve_right (hd0 n)
    have hall' : ∀ x : M, e T n • x = 0 := by
      let N : Submodule (ring T) M :=
        { carrier := {x | e T n • x = 0}
          add_mem' := fun {x y} hx hy => by
            simp only [Set.mem_ofPred_eq] at *
            rw [smul_add, hx, hy, add_zero]
          zero_mem' := smul_zero _
          smul_mem' := fun a x hx => by
            simp only [Set.mem_ofPred_eq] at *
            rw [← mul_smul, e_comm, mul_smul, hx, smul_zero] }
      have hle : span (ring T) (Set.range m) ≤ N := by
        rw [span_le]
        rintro _ ⟨i, rfl⟩
        exact hzero i
      intro x
      exact (hm ▸ hle) (Submodule.mem_top (x := x))
    have : e T n = 0 :=
      hfaith.eq_of_smul_eq_smul fun x => by rw [hall' x, zero_smul]
    exact e_ne_zero n this
  -- Step 4.
  obtain ⟨ε, hε⟩ := exists_glue (fun p : Fin k × Fin k => Φl p.2 (m p.1)) hcover
  obtain ⟨u, w, huw⟩ := exists_sum_mul_mul_eq_one hK hε
  let F : (Fin K × (Fin k × Fin k) → M) →ₗ[ring T] ring T :=
    { toFun := fun y => ∑ q : Fin K × (Fin k × Fin k), Φl q.2.2 (y q) * w q.1
      map_add' := fun y z => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  let y₀ : Fin K × (Fin k × Fin k) → M := fun q => (u q.1 * ε q.2) • m q.2.1
  have hF : F y₀ = 1 := by
    rw [← huw]
    change ∑ q : Fin K × (Fin k × Fin k), Φl q.2.2 ((u q.1 * ε q.2) • m q.2.1) * w q.1 = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  let eqv := Fintype.equivFin (Fin K × (Fin k × Fin k))
  refine ⟨Fintype.card (Fin K × (Fin k × Fin k)),
    F.comp (LinearMap.funLeft (ring T) M eqv), fun r => ⟨(r • y₀) ∘ eqv.symm, ?_⟩⟩
  change F ((r • y₀) ∘ eqv.symm ∘ eqv) = r
  rw [eqv.symm_comp_self, Function.comp_id, map_smul, hF, smul_eq_mul, mul_one]

/-- **`ring T` is right FPF** when `T` has common *left* denominators in `S` and is uniformly
simple. -/
theorem P_79_right_ring
    (hden : ∀ (m : ℕ) (q : Fin m → S), ∃ d : S, d ≠ 0 ∧ ∀ i, d * q i ∈ T)
    (hK : ∃ K : ℕ, ∀ c ∈ T, c ≠ 0 → ∃ u w : Fin K → S, (∀ l, u l ∈ T) ∧ (∀ l, w l ∈ T) ∧
      ∑ l, u l * c * w l = 1) :
    P_79.right (ring T) := by
  refine P_79.well_defined (opEquiv (T := T)).symm (P_79_ring (T := T.op) ?_ ?_)
  · intro m q
    obtain ⟨d, hd0, hd⟩ := hden m fun i => (q i).unop
    refine ⟨MulOpposite.op d, by simpa using hd0, fun i => ?_⟩
    rw [Subring.mem_op, MulOpposite.unop_mul, MulOpposite.unop_op]
    exact hd i
  · obtain ⟨K, hK⟩ := hK
    refine ⟨K, fun c hc hc0 => ?_⟩
    obtain ⟨u, w, hu, hw, h⟩ := hK c.unop hc (by simpa using hc0)
    refine ⟨fun l => MulOpposite.op (w l), fun l => MulOpposite.op (u l), hw, hu, ?_⟩
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_one, ← h, Finset.unop_sum, MulOpposite.unop_mul,
      MulOpposite.unop_op, mul_assoc]

end R_100919

end DartLean
