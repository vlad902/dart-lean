module

public import DartLean.Slop.FPF.ChainDomainFPF
public import DartLean.Slop.Localization.OreCentralMultiple

@[expose] public section

universe u

namespace DartLean

/-! # Left PIDs with central norms are left FPF

Let `R` be a domain in which every left ideal is principal and every nonzero `a` has a nonzero
**central** right multiple `a b` (a "norm"; e.g. `p · p̄` in `ℍ[X]`).  Then `R` is left FPF
(`PROP_000079`).

* `a b` central forces `b a = a b` (cancel `a` in `a (b a) = (a b) a = a (a b)`), so central
  norms give left Ore (`OreCentralMultiple.P_94_left`), boundedness, and right common
  denominators in the division ring `D = R⁰⁻¹R`.
* A f.g. faithful `M = Rᵏ/N` has a generator `g₀` with zero annihilator
  (`ChainDomainFPF.exists_torsionFree_generator`), so a `D`-linear `f : Dᵏ → D` kills `D N` but
  not `e₀`; clearing right denominators by a central `d` turns `f · d` into a nonzero `R`-linear
  `Λ : M → R`.
* The image of `Λ` is a nonzero principal left ideal `R b`, and `m ↦ Λ(m) b⁻¹` is a surjection
  `M ↠ R`.

This is the argument for `RING_000198 = ℍ[X]`, with the structure theorem for f.g.
modules over a PID replaced by linear algebra over `D`. -/

namespace CentralNormFPF

open OreLocalization nonZeroDivisors ChainDomainFPF

variable {R : Type u} [Ring R] [IsDomain R]

/-- Every nonzero element has a nonzero central right multiple. -/
def HasCentralNorm (R : Type u) [Ring R] : Prop :=
  ∀ a : R, a ≠ 0 → ∃ b : R, a * b ≠ 0 ∧ a * b ∈ Set.center R

omit [IsDomain R] in
theorem comm_of_mem_center {z : R} (hz : z ∈ Set.center R) (r : R) : z * r = r * z :=
  ((Set.mem_center_iff.mp hz).comm r).eq

theorem mul_comm_of_mem_center {a b : R} (ha : a ≠ 0) (hc : a * b ∈ Set.center R) :
    b * a = a * b := by
  refine mul_left_cancel₀ ha ?_
  rw [← mul_assoc, comm_of_mem_center hc a]

theorem oreSet_nonempty (hN : HasCentralNorm R) : Nonempty (OreSet R⁰) :=
  OreCentralMultiple.P_94_left fun s hs => by
    obtain ⟨b, hb0, hbc⟩ := hN s (nonZeroDivisors.ne_zero hs)
    have h := mul_comm_of_mem_center (nonZeroDivisors.ne_zero hs) hbc
    exact ⟨b, by rw [h]; exact mem_nonZeroDivisors_of_ne_zero hb0, by rw [h]; exact hbc⟩

theorem bdd (hN : HasCentralNorm R) (a : R) (ha : a ≠ 0) :
    ∃ t : R, t ≠ 0 ∧ ∀ r : R, ∃ c : R, t * r = c * a := by
  obtain ⟨b, hb0, hbc⟩ := hN a ha
  refine ⟨a * b, hb0, fun r => ⟨r * b, ?_⟩⟩
  rw [comm_of_mem_center hbc, mul_assoc, ← mul_comm_of_mem_center ha hbc]

open scoped Classical in
/-- **A left PID domain with central norms is left FPF.** -/
theorem P_79_left [IsPrincipalIdealRing R] (hN : HasCentralNorm R) : P_79.left R := by
  obtain ⟨inst⟩ := oreSet_nonempty hN
  intro M _ _ hfin hfaith
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨i₀, hi₀⟩ := exists_torsionFree_generator (bdd hN) g hg
  set lc : (Fin k → R) →ₗ[R] M := Fintype.linearCombination R g with hlcdef
  have hlc : ∀ c, lc c = ∑ i, c i • g i := fun c => Fintype.linearCombination_apply R g c
  set W : Submodule R[R⁰⁻¹] (Fin k → R[R⁰⁻¹]) :=
    Submodule.span R[R⁰⁻¹] (Set.range fun c : LinearMap.ker lc => fun i => DartLean.GoldieQuotient.ι (c.val i))
  have hP : ∀ w ∈ W, ∃ a : R, a ≠ 0 ∧ ∃ c ∈ LinearMap.ker lc, ∀ i, DartLean.GoldieQuotient.ι a * w i = DartLean.GoldieQuotient.ι (c i) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨1, one_ne_zero, c.val, c.property, fun i => by rw [map_one, one_mul]⟩
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, fun i => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, ha₁, c₁, hc₁, h₁⟩ := hx
      obtain ⟨a₂, ha₂, c₂, hc₂, h₂⟩ := hy
      obtain ⟨u, v, huv, hne⟩ : ∃ u v : R, u * a₁ = v * a₂ ∧ u * a₁ ≠ 0 := by
        obtain ⟨b₁, hb₁, hc₁'⟩ := hN a₁ ha₁
        obtain ⟨b₂, hb₂, hc₂'⟩ := hN a₂ ha₂
        refine ⟨a₂ * b₂ * b₁, a₁ * b₁ * b₂, ?_, ?_⟩
        · rw [mul_assoc, mul_comm_of_mem_center ha₁ hc₁', mul_assoc (a₁ * b₁),
            mul_comm_of_mem_center ha₂ hc₂', comm_of_mem_center hc₁']
        · rw [mul_assoc, mul_comm_of_mem_center ha₁ hc₁']
          exact mul_ne_zero hb₂ hb₁
      refine ⟨u * a₁, hne, u • c₁ + v • c₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hc₁) (Submodule.smul_mem _ _ hc₂),
        fun i => ?_⟩
      rw [Pi.add_apply, mul_add]
      nth_rewrite 2 [huv]
      rw [map_mul, map_mul, mul_assoc, mul_assoc, h₁, h₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    | smul d x _ hx =>
      obtain ⟨a, ha, c, hc, h⟩ := hx
      obtain ⟨r, s, hs, hsd⟩ := exists_mul_eq d
      obtain ⟨b, hb0, hbc⟩ := hN a ha
      have hba := mul_comm_of_mem_center ha hbc
      refine ⟨a * b * s, mul_ne_zero hb0 hs, (r * b) • c, Submodule.smul_mem _ _ hc,
        fun i => ?_⟩
      have hzr : DartLean.GoldieQuotient.ι (a * b) * DartLean.GoldieQuotient.ι r = DartLean.GoldieQuotient.ι r * DartLean.GoldieQuotient.ι (a * b) := by
        rw [← map_mul, ← map_mul, comm_of_mem_center hbc]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc DartLean.GoldieQuotient.ι (a * b * s) * (d * x i) = DartLean.GoldieQuotient.ι (a * b) * (DartLean.GoldieQuotient.ι s * d) * x i := by
            simp only [map_mul, mul_assoc]
        _ = DartLean.GoldieQuotient.ι r * DartLean.GoldieQuotient.ι (a * b) * x i := by rw [hsd, hzr]
        _ = DartLean.GoldieQuotient.ι r * DartLean.GoldieQuotient.ι b * (DartLean.GoldieQuotient.ι a * x i) := by
            rw [← hba]; simp only [map_mul, mul_assoc]
        _ = DartLean.GoldieQuotient.ι (r * b * c i) := by rw [h i]; simp only [map_mul]
  have hnot : (Pi.single i₀ (1 : R[R⁰⁻¹]) : Fin k → R[R⁰⁻¹]) ∉ W := by
    intro hmem
    obtain ⟨a, ha, c, hc, h⟩ := hP _ hmem
    have hci : ∀ i, c i = if i = i₀ then a else 0 := by
      intro i
      apply DartLean.GoldieQuotient.ι_injective
      rw [← h i]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hlcc : lc c = a • g i₀ := by
      rw [hlc]
      simp [hci]
    rw [LinearMap.mem_ker, hlcc] at hc
    exact ha (hi₀ a hc)
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_notMem hnot
  set cv : Fin k → R[R⁰⁻¹] := fun j => f (Pi.single j 1) with hcv
  have hfv : ∀ v : Fin k → R[R⁰⁻¹], f v = ∑ j, v j * cv j := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, cv]
  -- a common central right denominator
  have hden : ∀ t : Finset (Fin k), ∃ d : R, d ≠ 0 ∧ d ∈ Set.center R ∧
      ∀ j ∈ t, ∃ a : R, cv j * DartLean.GoldieQuotient.ι d = DartLean.GoldieQuotient.ι a := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, Set.one_mem_center, fun j hj => absurd hj
        (Finset.notMem_empty j)⟩
    | insert j t hj ih =>
      obtain ⟨d, hd0, hdc, hd⟩ := ih
      obtain ⟨r, s, hs, hsc⟩ := exists_mul_eq (cv j)
      obtain ⟨b, hb0, hbc⟩ := hN s hs
      have hjz : cv j * DartLean.GoldieQuotient.ι (s * b) = DartLean.GoldieQuotient.ι (b * r) := by
        refine mul_left_cancel₀ (ι_ne_zero hs) ?_
        rw [← mul_assoc, hsc, ← map_mul, ← map_mul, ← comm_of_mem_center hbc r, mul_assoc]
      refine ⟨s * b * d, mul_ne_zero hb0 hd0, Set.mul_mem_center hbc hdc, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact ⟨b * r * d, by rw [map_mul DartLean.GoldieQuotient.ι (s * b) d, ← mul_assoc, hjz, ← map_mul]⟩
      · obtain ⟨a, ha⟩ := hd j' hj'
        refine ⟨a * (s * b), ?_⟩
        rw [comm_of_mem_center hbc d, map_mul, ← mul_assoc, ha, ← map_mul]
  obtain ⟨d, hd0, hdc, hd⟩ := hden Finset.univ
  choose a ha using fun j => hd j (Finset.mem_univ j)
  have ha₀ : a i₀ ≠ 0 := by
    intro h0
    apply hf0
    change cv i₀ = 0
    have := ha i₀
    rw [h0, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (ι_ne_zero hd0)
  set Ψ : (Fin k → R) →ₗ[R] R := Fintype.linearCombination R a
  have hker : LinearMap.ker lc ≤ LinearMap.ker Ψ := by
    intro c hc
    have hW : (fun i => DartLean.GoldieQuotient.ι (c i)) ∈ W := Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    have h0 : f (fun i => DartLean.GoldieQuotient.ι (c i)) = 0 := hWf hW
    rw [hfv] at h0
    have h1 : (∑ j, DartLean.GoldieQuotient.ι (c j) * cv j) * DartLean.GoldieQuotient.ι d = DartLean.GoldieQuotient.ι (∑ j, c j * a j) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ha j, map_mul]
    rw [h0, zero_mul] at h1
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    apply DartLean.GoldieQuotient.ι_injective
    rw [map_zero, h1]
    simp only [smul_eq_mul]
  have hsurj : Function.Surjective lc := by
    rw [← LinearMap.range_eq_top, hlcdef, Fintype.range_linearCombination]
    exact hg
  set Λ : M →ₗ[R] R := (LinearMap.ker lc).liftQ Ψ hker ∘ₗ
    (lc.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hΛ : Λ (g i₀) = a i₀ := by
    have hgj : g i₀ = lc (Pi.single i₀ 1) := by
      rw [hlc, Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, one_smul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [Λ, LinearMap.comp_apply, hgj, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, smul_eq_mul, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the image of `Λ` is a nonzero principal left ideal `R b`
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (LinearMap.range Λ)).principal
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a i₀ ∈ LinearMap.range Λ := ⟨g i₀, hΛ⟩
    rw [hb, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
    exact ha₀ this
  set τ : R →ₗ[R] R := LinearMap.toSpanSingleton R R b
  have hτ : Function.Injective τ := fun x y hxy => by
    have : x * b = y * b := hxy
    exact mul_right_cancel₀ hb0 this
  have hrange : LinearMap.range Λ = LinearMap.range τ := by
    rw [hb, LinearMap.span_singleton_eq_range]
  let e : R ≃ₗ[R] LinearMap.range τ := LinearEquiv.ofInjective τ hτ
  let Λ' : M →ₗ[R] R := e.symm.toLinearMap ∘ₗ
    Λ.codRestrict (LinearMap.range τ) (fun m => by
      rw [← hrange]; exact LinearMap.mem_range_self Λ m)
  have hΛ' : Function.Surjective Λ' := by
    intro r
    obtain ⟨m, hm⟩ : (e r : R) ∈ LinearMap.range Λ := by rw [hrange]; exact (e r).property
    refine ⟨m, ?_⟩
    change e.symm ⟨Λ m, _⟩ = r
    rw [e.symm_apply_eq]
    exact Subtype.ext hm
  refine ⟨1, Λ' ∘ₗ LinearMap.proj 0, fun r => ?_⟩
  obtain ⟨m, hm⟩ := hΛ' r
  exact ⟨fun _ => m, by simp [hm]⟩

end CentralNormFPF

end DartLean
