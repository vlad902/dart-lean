module

public import DartLean.Slop.Socle.MaxRingPrincipal
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

/-!
# A max ring has no central regular non-units (Camillo's lemma)

V. P. Camillo, *On some rings whose modules have maximal submodules*, Proc. Amer. Math. Soc. **50**
(1975) 97–100, Theorem 1 (also Tuganbaev, *Rings Close to Regular*, 1.6): in a (right) max ring
every central regular element is a unit.  Left-handed here: if `d` is central, `x * d = 0 → x = 0`,
and `d` is not a unit, then `R` is not a left max ring (and, through `Rᵐᵒᵖ`, not a right one).

The proof reuses the colimit `⋃ₙ R d⁻ⁿ = lim→ (R --·d--> R --·d--> ⋯)` of
`DartLean/Slop/Socle/MaxRingPrincipal.lean`: if `R • u₀` is everything then `u₁ = x • u₀` gives
`x * d = 1`; otherwise the quotient `V` has a maximal submodule `P`, and for the least `n` with
`vₙ ∉ P`, `vₙ₊₁ = a • vₙ + p` multiplied by `d` gives `vₙ = a • vₙ₋₁ + d • p ∈ P`.
-/

universe u

namespace DartLean

namespace MaxRingCentralRegular

open MaxRingPrincipal

variable {R : Type u} [Ring R]

/-- Right multiplication by a power of a right-regular element is injective. -/
theorem pow_cancel {d : R} (hreg : ∀ x : R, x * d = 0 → x = 0) (k : ℕ) {x y : R}
    (h : x * d ^ k = y * d ^ k) : x = y := by
  induction k generalizing x y with
  | zero => simpa using h
  | succ k ih =>
    refine ih ?_
    rw [← sub_eq_zero] at h ⊢
    apply hreg
    rw [sub_mul, mul_assoc, mul_assoc, ← pow_succ]
    exact h

/-- **Camillo's lemma, core**: in a left max ring, a central right-regular element `d` has a left
inverse. -/
theorem exists_mul_eq_one {d : R} (hc : ∀ a : R, d * a = a * d)
    (hreg : ∀ x : R, x * d = 0 → x = 0)
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) : ∃ x : R, x * d = 1 := by
  classical
  set N : Submodule R (Colim d) := Submodule.span R {Colim.gen d 0} with hN_def
  by_cases hN : N = ⊤
  · have h1 : Colim.gen d 1 ∈ N := hN ▸ Submodule.mem_top
    rw [hN_def, Submodule.mem_span_singleton] at h1
    obtain ⟨x, hx⟩ := h1
    refine ⟨x, ?_⟩
    have h2 : Colim.of d 1 (x * d) = Colim.of d 0 x := by
      have hs : sysMap d 0 1 (Nat.zero_le 1) x = x * d := by simp
      rw [← hs]
      exact Module.DirectLimit.of_f
    have h3 : Colim.of d 1 (x * d) = Colim.of d 1 1 := by
      rw [h2, ← Colim.smul_gen, hx, Colim.gen]
    obtain ⟨j, hj1, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h3
    simp only [sysMap_apply] at hj
    exact pow_cancel hreg _ hj
  · exfalso
    have hnt : Nontrivial (Colim d ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
    obtain ⟨P, hP⟩ := hmax (Colim d ⧸ N) hnt
    set v : ℕ → (Colim d ⧸ N) := fun n => N.mkQ (Colim.gen d n) with hv_def
    have hv0 : v 0 ∈ P := by
      have hz : v 0 = 0 := by
        simp only [hv_def, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)
      rw [hz]; exact P.zero_mem
    have hvd : ∀ n, d • v (n + 1) = v n := by
      intro n
      rw [hv_def]
      simp only
      rw [← map_smul, Colim.smul_gen_succ]
    have hspan : ∀ z : Colim d ⧸ N, ∃ (n : ℕ) (x : R), x • v n = z := by
      intro z
      obtain ⟨w, rfl⟩ := N.mkQ_surjective z
      obtain ⟨n, x, hx⟩ := Colim.exists_gen d w
      exact ⟨n, x, by rw [hv_def]; simp only; rw [← map_smul, hx]⟩
    have hall : ∀ n, v n ∈ P := by
      intro n
      induction n with
      | zero => exact hv0
      | succ m hvm =>
        by_contra hn
        have hsup : Submodule.span R {v (m + 1)} ⊔ P = ⊤ := by
          refine hP.2 _ (lt_of_le_of_ne le_sup_right fun hcon => hn ?_)
          rw [hcon]
          exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        have hmem : v (m + 1 + 1) ∈ Submodule.span R {v (m + 1)} ⊔ P := by
          rw [hsup]; exact Submodule.mem_top
        rw [Submodule.mem_sup] at hmem
        obtain ⟨y, hy, p, hp, hsum⟩ := hmem
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        refine hn ?_
        have key : v (m + 1) = a • v m + d • p := by
          rw [← hvd (m + 1), ← hsum, smul_add, smul_smul, hc a, ← smul_smul, hvd m]
        rw [key]
        exact P.add_mem (P.smul_mem a hvm) (P.smul_mem d hp)
    refine hP.1 (eq_top_iff.2 fun z _ => ?_)
    obtain ⟨n, x, hx⟩ := hspan z
    exact hx ▸ P.smul_mem x (hall n)

/-- **Camillo's lemma** (Proc. AMS 50 (1975), Thm 1), left-handed: a ring with a central
right-regular non-unit is not a left max ring. -/
theorem not_P_148_left {d : R} (hc : ∀ a : R, d * a = a * d)
    (hreg : ∀ x : R, x * d = 0 → x = 0) (hnu : ¬ IsUnit d) : ¬ P_148.left R := by
  intro hmax
  obtain ⟨x, hx⟩ := exists_mul_eq_one hc hreg hmax
  exact hnu ⟨⟨d, x, by rw [hc, hx], hx⟩, rfl⟩

/-- **Camillo's lemma**, right-handed: a ring with a central regular non-unit is not a right max
ring. -/
theorem not_P_148_right {d : R} (hc : ∀ a : R, d * a = a * d)
    (hreg : ∀ x : R, x * d = 0 → x = 0) (hnu : ¬ IsUnit d) : ¬ P_148.right R := by
  refine not_P_148_left (d := MulOpposite.op d) (fun a => ?_) (fun x hx => ?_) ?_
  · exact MulOpposite.unop_injective (by simp [hc])
  · apply MulOpposite.unop_injective
    have : d * x.unop = 0 := by simpa using congrArg MulOpposite.unop hx
    rw [hc] at this
    simpa using hreg _ this
  · rwa [isUnit_op]

/-- Left max rings pass to surjective images. -/
theorem P_148_left_of_surjective {R S : Type u} [Ring R] [Ring S] (π : R →+* S)
    (hπ : Function.Surjective π) (h : P_148.left R) : P_148.left S := by
  intro M _ _ hnt
  let _ : Module R M := Module.compHom M π
  let e := compHomSubmoduleOrderIsoOfSurjective π hπ M
  obtain ⟨N, hN⟩ := h M hnt
  exact ⟨e N, (e.isCoatom_iff N).mpr hN⟩

/-- A ring surjecting onto a ring with a central right-regular non-unit is not a left max ring. -/
theorem not_P_148_left_of_surjective {R S : Type u} [Ring R] [Ring S] (π : R →+* S)
    (hπ : Function.Surjective π) {d : S} (hc : ∀ a : S, d * a = a * d)
    (hreg : ∀ x : S, x * d = 0 → x = 0) (hnu : ¬ IsUnit d) : ¬ P_148.left R :=
  fun h => not_P_148_left hc hreg hnu (P_148_left_of_surjective π hπ h)

/-- A ring surjecting onto a ring with a central right-regular non-unit is not a right max ring. -/
theorem not_P_148_right_of_surjective {R S : Type u} [Ring R] [Ring S] (π : R →+* S)
    (hπ : Function.Surjective π) {d : S} (hc : ∀ a : S, d * a = a * d)
    (hreg : ∀ x : S, x * d = 0 → x = 0) (hnu : ¬ IsUnit d) : ¬ P_148.right R := fun h =>
  not_P_148_right hc hreg hnu
    (P_148_left_of_surjective (S := Sᵐᵒᵖ) π.op
      (fun y => let ⟨x, hx⟩ := hπ y.unop; ⟨MulOpposite.op x, by simp [hx]⟩) h)

end MaxRingCentralRegular

end DartLean
