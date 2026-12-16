module

public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # Finite trace witnesses for restricted products

A finite trace certificate over the coefficient ring can be chosen independently at every
coordinate. A uniform bound on the number of terms makes it possible to assemble the certificates
into finitely many maps to the restricted product.
-/

namespace DartLean

open Filter

variable {D : Type*} [Ring D] [Nontrivial D] (S : Subring D)

local notation "A" => RestrictedProduct (fun _ : ℕ => D) (fun _ => (S : Set D)) cofinite

private def restrictedSingle (i : ℕ) (d : D) : A :=
  RestrictedProduct.mk (fun j => if j = i then d else 0)
    ((eventually_cofinite_ne i).mono fun _ hj => by simp [hj])

theorem P_79_left_of_restrictedProduct
    (htrace : ∀ m : ℕ, ∃ n : ℕ,
      ∀ K : Submodule D (Fin m → D), K ≠ ⊤ →
        ∃ (a b : Fin n → Fin m → S),
          (∀ k w, w ∈ K → ∑ j, w j * (a k j : D) = 0) ∧
          (∑ k, ∑ j, (b k j : D) * (a k j : D)) = 1) :
    P_79.left A := by
  classical
  intro M _ _ hfin hfaith
  obtain ⟨m, gen, hgen⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let π := Fintype.linearCombination A gen
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hgen
  let K (i : ℕ) : Submodule D (Fin m → D) :=
    { carrier := {w | π (fun j => restrictedSingle S i (w j)) = 0}
      zero_mem' := by
        have hz : (fun j : Fin m => restrictedSingle S i ((0 : Fin m → D) j)) = 0 := by
          funext j
          apply RestrictedProduct.ext
          intro l
          simp [restrictedSingle]
        change π _ = 0
        rw [hz, map_zero]
      add_mem' := by
        intro u v hu hv
        have ha : (fun j : Fin m => restrictedSingle S i ((u + v) j)) =
            (fun j => restrictedSingle S i (u j)) + fun j => restrictedSingle S i (v j) := by
          funext j
          apply RestrictedProduct.ext
          intro l
          by_cases h : l = i <;> simp [restrictedSingle, h]
        change π _ = 0 at hu hv ⊢
        rw [ha, map_add, hu, hv, add_zero]
      smul_mem' := by
        intro d u hu
        have hs : (fun j : Fin m => restrictedSingle S i ((d • u) j)) =
            restrictedSingle S i d • (fun j => restrictedSingle S i (u j)) := by
          funext j
          apply RestrictedProduct.ext
          intro l
          by_cases h : l = i <;> simp [restrictedSingle, h, smul_eq_mul]
        change π _ = 0 at hu ⊢
        rw [hs, LinearMap.map_smul, hu, smul_zero] }
  have hcut (i : ℕ) (v : Fin m → A) :
      (fun j => restrictedSingle S i (v j i)) = restrictedSingle S i 1 • v := by
    funext j
    apply RestrictedProduct.ext
    intro l
    by_cases h : l = i
    · subst l
      simp [restrictedSingle, smul_eq_mul]
    · simp [restrictedSingle, h, smul_eq_mul]
  have hproper (i : ℕ) : K i ≠ ⊤ := by
    intro hi
    have hz : ∀ x : M, restrictedSingle S i 1 • x = (0 : A) • x := by
      intro x
      obtain ⟨v, rfl⟩ := hπ x
      have hmem : (fun j => v j i) ∈ K i := by simp [hi]
      change π (fun j => restrictedSingle S i (v j i)) = 0 at hmem
      rwa [hcut, LinearMap.map_smul, ← zero_smul A (π v)] at hmem
    have hzero := hfaith.eq_of_smul_eq_smul hz
    apply one_ne_zero (α := D)
    simpa [restrictedSingle] using congrArg (fun r : A => r i) hzero
  obtain ⟨n, hn⟩ := htrace m
  choose a b hab hsum using fun i => hn (K i) (hproper i)
  let c (k : Fin n) (j : Fin m) : A :=
    RestrictedProduct.mk (fun i => (a i k j : D)) (.of_forall fun i => (a i k j).property)
  let v (k : Fin n) (j : Fin m) : A :=
    RestrictedProduct.mk (fun i => (b i k j : D)) (.of_forall fun i => (b i k j).property)
  let φ (k : Fin n) := Fintype.linearCombination A (c k)
  have hker (k : Fin n) : LinearMap.ker π ≤ LinearMap.ker (φ k) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply RestrictedProduct.ext
    intro i
    have hmem : (fun j => x j i) ∈ K i := by
      change π (fun j => restrictedSingle S i (x j i)) = 0
      rw [hcut, LinearMap.map_smul, LinearMap.mem_ker.mp hx, smul_zero]
    let ev : A →+* D := RestrictedProduct.evalRingHom (fun _ : ℕ => D) i
    change ev (φ k x) = ev 0
    simpa [φ, Fintype.linearCombination_apply, smul_eq_mul, map_sum, map_mul, c, ev] using
      hab i k (fun j => x j i) hmem
  let ψ (k : Fin n) : M →ₗ[A] A :=
    ((LinearMap.ker π).liftQ (φ k) (hker k)).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hψ (k : Fin n) (x : Fin m → A) : ψ k (π x) = φ k x := by
    simp [ψ, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  let g : (Fin n → M) →ₗ[A] A := ∑ k, (ψ k).comp (LinearMap.proj k)
  have hone : g (fun k => π (v k)) = 1 := by
    apply RestrictedProduct.ext
    intro i
    let ev : A →+* D := RestrictedProduct.evalRingHom (fun _ : ℕ => D) i
    change ev (g (fun k => π (v k))) = ev 1
    simpa [g, hψ, φ, Fintype.linearCombination_apply, smul_eq_mul, map_sum, map_mul, c, v, ev]
      using hsum i
  exact ⟨n, g, fun r => ⟨r • (fun k => π (v k)), by rw [LinearMap.map_smul, hone, smul_eq_mul, mul_one]⟩⟩

/-- The uniform trace condition in Herbera–Menal, Proposition 1.5(ii), suffices
for left FPF when the coordinate division ring is obtained by taking fractions.
The right denominator clears a nonzero functional on each proper quotient of a finite
free module. Each map out of the resulting left ideal is a right multiplication in the
division ring, since any two elements of the left ideal have a common left multiple. -/
theorem P_79_left_of_restrictedProduct_of_uniform_trace {E : Type*} [DivisionRing E]
    (T : Subring E)
    (hleft : ∀ x : E, ∃ d : T, d ≠ 0 ∧ (d : E) * x ∈ T)
    (hright : ∀ (m : ℕ) (x : Fin m → E),
      ∃ d : T, d ≠ 0 ∧ ∀ j, x j * (d : E) ∈ T)
    (htrace : ∀ m : ℕ, ∃ n : ℕ, ∀ I : Ideal T, I ≠ ⊥ →
      (∃ gen : Fin m → T, Ideal.span (Set.range gen) = I) →
      ∃ (f : Fin n → I →ₗ[T] T) (y : Fin n → I), ∑ k, f k (y k) = 1) :
    P_79.left (RestrictedProduct (fun _ : ℕ => E) (fun _ => (T : Set E)) cofinite) := by
  classical
  apply P_79_left_of_restrictedProduct T
  intro m
  obtain ⟨n, hn⟩ := htrace m
  refine ⟨n, fun K hK => ?_⟩
  obtain ⟨ψ, hψ, hker⟩ := K.exists_dual_map_eq_bot_of_lt_top hK.lt_top inferInstance
  let e (j : Fin m) : Fin m → E := Pi.single j 1
  obtain ⟨d, hd, hx⟩ := hright m fun j => ψ (e j)
  let x (j : Fin m) : T := ⟨ψ (e j) * d, hx j⟩
  let I : Ideal T := Ideal.span (Set.range x)
  have he (v : Fin m → E) : (∑ j, v j • e j) = v := by
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hψx (v : Fin m → E) : (∑ j, v j * (x j : E)) = ψ v * d := by
    conv_rhs => rw [← he v, map_sum, Finset.sum_mul]
    simp only [map_smul, smul_eq_mul, mul_assoc]
    rfl
  have hxI (j : Fin m) : x j ∈ I := Ideal.subset_span ⟨j, rfl⟩
  have hI : I ≠ ⊥ := by
    intro hi
    have hz (j : Fin m) : (x j : E) = 0 := by
      have hh := hxI j
      rw [hi, Submodule.mem_bot] at hh
      exact congrArg Subtype.val hh
    apply hψ
    apply LinearMap.ext
    intro v
    have hh := hψx v
    simp [hz] at hh
    exact hh.resolve_right hd
  obtain ⟨f, y, hy⟩ := hn I hI ⟨x, rfl⟩
  have hexpand (u : I) : ∃ c : Fin m → T, (∑ j, c j * x j) = u := by
    have hu := u.property
    change (u : T) ∈ Submodule.span T (Set.range x) at hu
    rw [← Fintype.range_linearCombination] at hu
    obtain ⟨c, hc⟩ := hu
    exact ⟨c, by simpa [Fintype.linearCombination_apply, smul_eq_mul] using hc⟩
  choose b hb using fun k => hexpand (y k)
  have hex : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.mpr fun _ hz => (Submodule.mem_bot T).mpr (h _ hz))
  obtain ⟨z, hzI, hz⟩ := hex
  let t : I := ⟨z, hzI⟩
  have ht : (z : E) ≠ 0 := fun h => hz (Subtype.ext h)
  let q (k : Fin n) : E := (z : E)⁻¹ * (f k t : E)
  have hq (k : Fin n) (u : I) : (u : E) * q k = (f k u : E) := by
    obtain ⟨s, hs, hsx⟩ := hleft ((u : E) * (z : E)⁻¹)
    let r : T := ⟨(s : E) * ((u : E) * (z : E)⁻¹), hsx⟩
    have hr : r • t = s • u := by
      apply Subtype.ext
      apply Subtype.ext
      change ((s : E) * ((u : E) * (z : E)⁻¹)) * (z : E) = (s : E) * (u : E)
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hfr := congrArg (fun w : I => (f k w : E)) hr
    simp only [map_smul, smul_eq_mul] at hfr
    change (r : E) * (f k t : E) = (s : E) * (f k u : E) at hfr
    apply mul_left_cancel₀ (show (s : E) ≠ 0 from fun e => hs (Subtype.ext e))
    rw [← hfr]
    simp [q, r, mul_assoc]
  let a (k : Fin n) (j : Fin m) : T := f k ⟨x j, hxI j⟩
  have ha (k : Fin n) (j : Fin m) : (a k j : E) = (x j : E) * q k :=
    (hq k ⟨x j, hxI j⟩).symm
  refine ⟨a, b, fun k w hw => ?_, ?_⟩
  · have hzero : ψ w = 0 := by
      have hh : ψ w ∈ K.map ψ := ⟨w, hw, rfl⟩
      rwa [hker, Submodule.mem_bot] at hh
    simp only [ha, ← mul_assoc, ← Finset.sum_mul]
    rw [hψx, hzero, zero_mul, zero_mul]
  · have hrow (k : Fin n) : (∑ j, (b k j : E) * ↑(a k j)) = (f k (y k) : E) := by
      simp only [ha, ← mul_assoc, ← Finset.sum_mul, ← Subring.coe_mul]
      change (∑ j, T.subtype (b k j * x j)) * q k = _
      rw [← map_sum, hb k]
      exact hq k (y k)
    simp only [hrow]
    change ∑ k, T.subtype (f k (y k)) = _
    rw [← map_sum, hy, map_one]

end DartLean
