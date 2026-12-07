module

public import DartLean.Slop.CSContinuous.PInjUniformCSHelpers
public import DartLean.Slop.PI.KaplanskyFull
public import DartLean.Slop.PI.PISurjective
public import TauCeti.RingTheory.CohenMacaulay.Ring

@[expose] public section

universe u

namespace DartLean

namespace PInjCSPI

/-! # Linear algebra over a division ring finite over a central subfield

Let `Δ` be a division ring, finite-dimensional over a central subfield `K`, and `E ⊆ Δ` a division
subring with `Δ` finite-dimensional as a left `E`-space.

* `exists_pi`: there is a nonzero additive `π : Δ → E` such that
  every left `E`-linear `μ : Δ → E` is `x ↦ π (x d)` for some `d`.  Proof: `B = E K` is a division
  ring with an `E`-basis `c` of central elements containing `1`; with `π₁ = c`-coordinate of `1`,
  `β ↦ (π₁ (cᵢ β))ᵢ` is an injective left `E`-linear endomorphism of `B`, so every `E`-functional on
  `B` is `π₁ (· β)` (`exists_eq_pi₁`).  Over `B`, `d ↦ (λ₀ (vⱼ d))ⱼ` is an injective `K`-linear
  endomorphism of `Δ` (`v` a `B`-basis), so every `B`-functional is `λ₀ (· d)` (`exists_eq_lam₀`).
  Then `π = π₁ ∘ λ₀`.
* `mem_of_ce`: if `W ⊆ Δ^L` is a left `E`-subspace and `v₀` satisfies the
  "every coordinate is hit" condition — for every `d` with `Σ v₀ₗ dₗ ≠ 0`, `w ↦ Σ wₗ dₗ` maps `W`
  onto `Δ` — then `v₀ ∈ W`: otherwise an `E`-functional killing `W` but not `v₀` has the form
  `π (Σ xₗ dₗ)`.
-/

/-- A division subring. -/
structure DivSub (Δ : Type*) [DivisionRing Δ] extends Subring Δ where
  inv_mem' : ∀ x ∈ carrier, x⁻¹ ∈ carrier

namespace DivSub

variable {Δ : Type*} [DivisionRing Δ]

instance : SetLike (DivSub Δ) Δ where
  coe E := E.carrier
  coe_injective := fun ⟨p, _⟩ ⟨q, _⟩ h => by
    congr
    exact SetLike.coe_injective h

instance : SubfieldClass (DivSub Δ) Δ where
  add_mem {E} := E.toSubring.add_mem
  zero_mem E := E.toSubring.zero_mem
  one_mem E := E.toSubring.one_mem
  mul_mem {E} := E.toSubring.mul_mem
  neg_mem {E} := E.toSubring.neg_mem
  inv_mem {E} x := E.inv_mem' x

instance (E : DivSub Δ) : Module E Δ := Module.compHom Δ (SubringClass.subtype E)

theorem smul_def {E : DivSub Δ} (e : E) (x : Δ) : e • x = (e : Δ) * x := rfl

end DivSub

open DivSub

variable {Δ : Type*} [DivisionRing Δ] (K : Type*) [Field K] [Algebra K Δ]

section B

variable (E : DivSub Δ)

/-- `B = E K`, the left `E`-span of `K`. -/
def Bspan : Submodule E Δ := Submodule.span E (Set.range (algebraMap K Δ))

variable {K E}

theorem algebraMap_mem_Bspan (k : K) : algebraMap K Δ k ∈ Bspan K E :=
  Submodule.subset_span ⟨k, rfl⟩

theorem one_mem_Bspan : (1 : Δ) ∈ Bspan K E := by
  simpa using algebraMap_mem_Bspan (E := E) (1 : K)

theorem coe_mem_Bspan (e : E) : (e : Δ) ∈ Bspan K E := by
  simpa [smul_def] using (Bspan K E).smul_mem e one_mem_Bspan

theorem algebraMap_mul_mem (k : K) {y : Δ} (hy : y ∈ Bspan K E) :
    algebraMap K Δ k * y ∈ Bspan K E := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k', rfl⟩ := hx
    rw [← map_mul]; exact algebraMap_mem_Bspan _
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul e x _ hx =>
    have : algebraMap K Δ k * (e • x) = e • (algebraMap K Δ k * x) := by
      rw [smul_def, smul_def, ← mul_assoc, Algebra.commutes, mul_assoc]
    rw [this]; exact (Bspan K E).smul_mem e hx

theorem mul_mem_Bspan {x y : Δ} (hx : x ∈ Bspan K E) (hy : y ∈ Bspan K E) :
    x * y ∈ Bspan K E := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact algebraMap_mul_mem k hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul e x _ hx => rw [smul_def, mul_assoc]; exact (Bspan K E).smul_mem e hx

/-- Right multiplication by `β ∈ B` as a left `E`-linear endomorphism of `B`. -/
def rmul (β : Bspan K E) : Bspan K E →ₗ[E] Bspan K E where
  toFun x := ⟨x * β, mul_mem_Bspan x.property β.property⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' e x := Subtype.ext (by simp [smul_def, mul_assoc])

@[simp] theorem rmul_apply (β x : Bspan K E) : (rmul β x : Δ) = x * β := rfl

theorem inv_mem_Bspan [Module.Finite E Δ] {b : Δ} (hb : b ∈ Bspan K E) : b⁻¹ ∈ Bspan K E := by
  by_cases hb0 : b = 0
  · rw [hb0, inv_zero]; exact zero_mem _
  have hinj : Function.Injective (rmul (⟨b, hb⟩ : Bspan K E)) := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    simp only [rmul_apply] at this
    exact Subtype.ext (mul_right_cancel₀ hb0 this)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨1, one_mem_Bspan⟩
  have hx' : (x : Δ) * b = 1 := congrArg Subtype.val hx
  have : (x : Δ) = b⁻¹ := by rw [← mul_one (x : Δ), ← mul_inv_cancel₀ hb0, ← mul_assoc, hx', one_mul]
  exact this ▸ x.property

variable (K E) in
/-- `B = E K` as a division subring. -/
def Bsub [Module.Finite E Δ] : DivSub Δ where
  carrier := Bspan K E
  mul_mem' := mul_mem_Bspan
  one_mem' := one_mem_Bspan
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem
  inv_mem' _ := inv_mem_Bspan

theorem mem_Bsub [Module.Finite E Δ] {x : Δ} : x ∈ Bsub K E ↔ x ∈ Bspan K E := Iff.rfl

/-- `B` has an `E`-basis of central elements (images of `K`) containing `1`. -/
theorem exists_central_basis [Module.Finite E Δ] :
    ∃ (ι : Type u_1) (_ : Fintype ι) (c : Module.Basis ι E (Bspan K E)) (i₁ : ι),
      (c i₁ : Δ) = 1 ∧ ∀ i, ∃ k : K, (c i : Δ) = algebraMap K Δ k := by
  have hs : LinearIndepOn E id ({1} : Set Δ) := (linearIndepOn_singleton_iff E).2 one_ne_zero
  have hst : ({1} : Set Δ) ⊆ Set.range (algebraMap K Δ) := by
    simp only [Set.singleton_subset_iff]; exact ⟨1, map_one _⟩
  obtain ⟨b, hbt, hsb, htb, hli⟩ := exists_linearIndepOn_id_extension hs hst
  have hli' : LinearIndependent E (Subtype.val : b → Δ) := hli
  have hspan : Submodule.span E (Set.range (Subtype.val : b → Δ)) = Bspan K E := by
    rw [Subtype.range_coe]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 htb)
  have : Finite b := hli'.finite
  let _ : Fintype b := Fintype.ofFinite b
  refine ⟨b, inferInstance, (Module.Basis.span hli').map (LinearEquiv.ofEq _ _ hspan),
    ⟨1, hsb rfl⟩, ?_, fun i => ?_⟩
  · simp [Module.Basis.span_apply]
  · obtain ⟨k, hk⟩ := hbt i.property
    exact ⟨k, by simp [Module.Basis.span_apply, hk]⟩

/-- With a central basis `c ∋ 1` and `π₁` the `1`-coordinate, every `E`-functional on
`B` is `π₁ (· β)`. -/
theorem exists_eq_pi₁ [Module.Finite E Δ] {ι : Type*} [Finite ι] (c : Module.Basis ι E (Bspan K E))
    (i₁ : ι) (h1 : (c i₁ : Δ) = 1) (hc : ∀ i, ∃ k : K, (c i : Δ) = algebraMap K Δ k)
    (f : Bspan K E →ₗ[E] E) : ∃ β : Bspan K E, f = c.coord i₁ ∘ₗ rmul β := by
  cases nonempty_fintype ι
  have hcomm : ∀ i (e : E) (x : Δ), (c i : Δ) * ((e : Δ) * x) = (e : Δ) * ((c i : Δ) * x) := by
    intro i e x
    obtain ⟨k, hk⟩ := hc i
    rw [hk, ← mul_assoc, Algebra.commutes, mul_assoc]
  have hπ1 : c.coord i₁ ⟨1, one_mem_Bspan⟩ = 1 := by
    have : (⟨1, one_mem_Bspan⟩ : Bspan K E) = c i₁ := Subtype.ext h1.symm
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let T : Bspan K E →ₗ[E] Bspan K E :=
    { toFun := fun β => c.equivFun.symm fun i => c.coord i₁ (rmul β (c i))
      map_add' := fun β γ => by
        rw [← map_add]; congr 1; funext i
        rw [Pi.add_apply, ← map_add]; congr 1; exact Subtype.ext (by simp [mul_add])
      map_smul' := fun e β => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; funext i
        rw [Pi.smul_apply, ← map_smul]; congr 1
        exact Subtype.ext (by simp [smul_def, hcomm]) }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    have h0 : ∀ i, c.coord i₁ (rmul β (c i)) = 0 := fun i => by
      have := congrFun (c.equivFun.symm.injective (hβ.trans (map_zero _).symm)) i
      simpa using this
    have hall : c.coord i₁ ∘ₗ rmul β = 0 := c.ext fun i => by simpa using h0 i
    by_contra hne
    have hβ0 : (β : Δ) ≠ 0 := fun h => hne (Subtype.ext h)
    have := LinearMap.congr_fun hall ⟨(β : Δ)⁻¹, inv_mem_Bspan β.property⟩
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
    have heq : rmul β ⟨(β : Δ)⁻¹, inv_mem_Bspan β.property⟩ = ⟨1, one_mem_Bspan⟩ :=
      Subtype.ext (by simp [inv_mul_cancel₀ hβ0])
    rw [heq, hπ1] at this
    exact one_ne_zero this
  obtain ⟨β, hβ⟩ := (LinearMap.injective_iff_surjective.1 hinj) (c.equivFun.symm fun i => f (c i))
  refine ⟨β, c.ext fun i => ?_⟩
  have := congrFun (c.equivFun.symm.injective hβ) i
  exact this.symm

end B

section StepI

/-- A division subring containing `K` has `Δ` finite over it. -/
theorem finite_of_algebraMap_mem (B : DivSub Δ) (hK : ∀ k, algebraMap K Δ k ∈ B)
    [FiniteDimensional K Δ] : Module.Finite B Δ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := Δ)
  refine ⟨⟨s, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  have hx : x ∈ Submodule.span K (s : Set Δ) := hs ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul k y _ hy =>
    have : k • y = (⟨algebraMap K Δ k, hK k⟩ : B) • y := by rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hy

/-- Right multiplication by `d` as a left `B`-linear map. -/
def rmulΔ (B : DivSub Δ) (d : Δ) : Δ →ₗ[B] Δ where
  toFun x := x * d
  map_add' x y := add_mul _ _ _
  map_smul' b x := by simp [smul_def, mul_assoc]

/-- **Step (i)**: for `B ⊇ K`, every left `B`-functional `Δ → B` is `λ₀ (· d)`. -/
theorem exists_eq_lam₀ (B : DivSub Δ) (hK : ∀ k, algebraMap K Δ k ∈ B) [FiniteDimensional K Δ]
    (lam₀ : Δ →ₗ[B] B) (h0 : lam₀ ≠ 0) (lam : Δ →ₗ[B] B) :
    ∃ d : Δ, lam = lam₀ ∘ₗ rmulΔ B d := by
  have := finite_of_algebraMap_mem K B hK
  let v := Module.Free.chooseBasis B Δ
  have hcomm : ∀ (k : K) (x d : Δ), x * (k • d) =
      (⟨algebraMap K Δ k, hK k⟩ : B) • (x * d) := by
    intro k x d; rw [smul_def, Algebra.smul_def]; simp only
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
  let F : Δ → (Module.Free.ChooseBasisIndex B Δ → B) := fun d j => lam₀ (v j * d)
  let T : Δ →ₗ[K] Δ :=
    { toFun := fun d => v.equivFun.symm (F d)
      map_add' := fun d d' => by
        rw [← map_add]; congr 1; funext j; simp [F, mul_add]
      map_smul' := fun k d => by
        have : F (k • d) = (⟨algebraMap K Δ k, hK k⟩ : B) • F d := by
          funext j; simp only [F, hcomm, map_smul, Pi.smul_apply]
        rw [this, map_smul, RingHom.id_apply, smul_def, Algebra.smul_def] }
  have hF : ∀ d, F d = 0 → d = 0 := by
    intro d hd
    have hz : lam₀ ∘ₗ rmulΔ B d = 0 := v.ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.zero_apply]; exact congrFun hd j
    by_contra hne
    apply h0
    ext x
    have := LinearMap.congr_fun hz (x * d⁻¹)
    simpa [rmulΔ, mul_assoc, inv_mul_cancel₀ hne] using this
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    exact hF d (v.equivFun.symm.injective (hd.trans (map_zero _).symm))
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.1 hinj) (v.equivFun.symm fun j => lam (v j))
  refine ⟨d, v.ext fun j => ?_⟩
  have := congrFun (v.equivFun.symm.injective hd) j
  simpa [F, rmulΔ] using this.symm

end StepI

section LemmaPI

/-- For a division subring `E ⊆ Δ`, there is a nonzero additive `π : Δ → E` through which every
left `E`-linear functional on `Δ` factors as `x ↦ π (x d)`. -/
theorem exists_pi [FiniteDimensional K Δ] (E : DivSub Δ) [Module.Finite E Δ] :
    ∃ π : Δ →+ E, (∃ x, π x ≠ 0) ∧ ∀ μ : Δ →ₗ[E] E, ∃ d, ∀ x, μ x = π (x * d) := by
  obtain ⟨ι, _, c, i₁, h1, hc⟩ := exists_central_basis (K := K) (E := E)
  set B := Bsub K E
  have hKB : ∀ k, algebraMap K Δ k ∈ B := algebraMap_mem_Bspan
  have := finite_of_algebraMap_mem K B hKB
  let v := Module.Free.chooseBasis B Δ
  obtain ⟨j₀⟩ := v.index_nonempty
  let lam₀ : Δ →ₗ[B] B := v.coord j₀
  have hlam₀ : lam₀ (v j₀) = 1 := by simp [lam₀]
  have h0 : lam₀ ≠ 0 := fun h => by simp [h] at hlam₀
  let toS : B →+ Bspan K E := { toFun := fun b => ⟨b, b.property⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let π : Δ →+ E := (c.coord i₁).toAddMonoidHom.comp (toS.comp lam₀.toAddMonoidHom)
  refine ⟨π, ⟨v j₀, ?_⟩, fun μ => ?_⟩
  · have : toS (lam₀ (v j₀)) = c i₁ := Subtype.ext (by rw [hlam₀, h1]; rfl)
    simp only [π, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, this,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  let f : Module.Free.ChooseBasisIndex B Δ → Bspan K E →ₗ[E] E := fun j =>
    { toFun := fun y => μ ((y : Δ) * v j)
      map_add' := fun y z => by simp [add_mul]
      map_smul' := fun e y => by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        simp [smul_def, mul_assoc] }
  choose β hβ using fun j => exists_eq_pi₁ c i₁ h1 hc (f j)
  let lam : Δ →ₗ[B] B := v.constr ℕ fun j => (⟨β j, (β j).property⟩ : B)
  obtain ⟨d, hd⟩ := exists_eq_lam₀ K B hKB lam₀ h0 lam
  refine ⟨d, fun x => ?_⟩
  have key : μ x = c.coord i₁ (toS (lam x)) := by
    conv_lhs => rw [← v.sum_repr x]
    conv_rhs => rw [← v.sum_repr x]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfj := LinearMap.congr_fun (hβ j) ⟨(v.repr x j : Δ), (v.repr x j).property⟩
    have h2 : toS (lam (v.repr x j • v j)) = rmul (β j) ⟨(v.repr x j : Δ), (v.repr x j).property⟩ := by
      rw [map_smul, Module.Basis.constr_basis]; rfl
    rw [h2, ← LinearMap.comp_apply, ← hfj]
    rfl
  rw [key, hd]
  rfl

/-- The "every coordinate is hit" condition puts `v₀` in the `E`-subspace. -/
theorem mem_of_ce [FiniteDimensional K Δ] (E : DivSub Δ) [Module.Finite E Δ] {L : Type*}
    [Fintype L] (W : Submodule E (L → Δ)) (v₀ : L → Δ)
    (hce : ∀ d : L → Δ, ∑ l, v₀ l * d l ≠ 0 → ∀ δ : Δ, ∃ w ∈ W, ∑ l, w l * d l = δ) :
    v₀ ∈ W := by
  classical
  by_contra hv
  obtain ⟨μ, hμv, hμW⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨π, ⟨x₀, hx₀⟩, hπ⟩ := exists_pi K E
  choose d hd using fun l => hπ (μ ∘ₗ LinearMap.single E (fun _ => Δ) l)
  have hμ : ∀ x : L → Δ, μ x = π (∑ l, x l * d l) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simpa using hd l (x l)
  have hne : ∑ l, v₀ l * d l ≠ 0 := fun h => hμv (by rw [hμ, h, map_zero])
  obtain ⟨w, hw, hwd⟩ := hce d hne x₀
  apply hx₀
  rw [← hwd, ← hμ]
  exact hμW hw

end LemmaPI

section Kaplansky

variable {A : Type u} [Ring A]

/-- **Kaplansky**: for a simple module `S` over a PI ring, `End_A(S)` is finite-dimensional over a
central subfield (the centre of the primitive PI ring `A ⧸ ann(S)`, which acts on `S` by
`A`-endomorphisms; `S` is cyclic over `A ⧸ ann(S)`, which is finite over its centre). -/
theorem exists_field_end (h51 : P_51 A) (S : Type u) [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra K (Module.End A S)),
      FiniteDimensional K (Module.End A S) := by
  classical
  let I := Module.annihilator A S
  let R' := A ⧸ I
  let _ : Module R' S := Module.quotientAnnihilator
  have hmk : ∀ (a : A) (x : S), (Ideal.Quotient.mk I a : R') • x = a • x := fun _ _ => rfl
  have hs : IsSimpleModule R' S := by
    have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator A S).semilinearMap Function.bijective_id).mp inferInstance
  have hfaith : FaithfulSMul R' S := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
    have := hab m
    change a • m = b • m at this
    rw [sub_smul, this, sub_self]
  have h74 : P_74.left R' := ⟨S, inferInstance, inferInstance, hs, hfaith⟩
  have h51' : P_51 R' := P51.P_51_of_surjective _ Ideal.Quotient.mk_surjective h51
  obtain ⟨-, hfield, hfin, -⟩ := PICentralSimple.kaplansky_full h74 h51'
  let _ : Field (Subring.center R') := hfield.toField
  have hcomm : ∀ (k : Subring.center R') (a : A) (x : S),
      (k : R') • (a • x) = a • ((k : R') • x) := by
    intro k a x
    rw [← hmk, ← hmk, smul_smul, smul_smul, Subring.mem_center_iff.1 k.property]
  let κ : Subring.center R' →+* Module.End A S :=
    { toFun := fun k =>
        { toFun := fun x => (k : R') • x
          map_add' := fun x y => smul_add _ x y
          map_smul' := fun a x => hcomm k a x }
      map_one' := by ext x; simp
      map_mul' := fun k k' => by ext x; simp [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun k k' => by ext x; simp [add_smul] }
  have hκ : ∀ k x, κ k x = (k : R') • x := fun _ _ => rfl
  let _ : Algebra (Subring.center R') (Module.End A S) := κ.toAlgebra' fun k δ => by
    ext x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (k : R')
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hκ, hκ, ← ha, hmk, hmk, δ.map_smul]
  refine ⟨Subring.center R', inferInstance, inferInstance, ?_⟩
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  obtain ⟨-, hsurjA⟩ := (isSimpleModule_iff_toSpanSingleton_surjective).1 (inferInstance :
    IsSimpleModule A S)
  obtain ⟨-, hsurjR⟩ := (isSimpleModule_iff_toSpanSingleton_surjective).1 hs
  let _ : Module (Subring.center R') S :=
    Module.compHom S (algebraMap (Subring.center R') (Module.End A S))
  have hsm : ∀ (k : Subring.center R') (x : S), k • x = (k : R') • x := fun _ _ => rfl
  let g : R' →ₗ[Subring.center R'] S :=
    { toFun := fun r => r • v
      map_add' := fun r r' => add_smul _ _ _
      map_smul' := fun k r => by
        rw [RingHom.id_apply, hsm, ← mul_smul]; rfl }
  have : Module.Finite (Subring.center R') S :=
    Module.Finite.of_surjective g fun x => by
      obtain ⟨r, hr⟩ := hsurjR v hv x
      exact ⟨r, hr⟩
  let ev : Module.End A S →ₗ[Subring.center R'] S :=
    { toFun := fun δ => δ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective ev fun δ δ' h => ?_
  ext x
  obtain ⟨a, rfl⟩ := hsurjA v hv x
  simp only [LinearMap.toSpanSingleton_apply, map_smul]
  exact congrArg (a • ·) h

end Kaplansky

section Row

open PInjCS MulOpposite

variable (A : Type u) [Ring A]

/-- A target row `A g` (`g` local) with its socle generator `s` (`0 ≠ s ∈ l(J) g`) in a right
P-injective ring. -/
structure Row where
  g : A
  s : A
  hP : RPInj A
  loc : IsLocalIdempotent g
  hs0 : s ≠ 0
  hsg : s * g = s
  hsJ : ∀ j ∈ Ring.jacobson A, s * j = 0

variable {A} [IsArtinianRing A] (R : Row A)

namespace Row

/-- The socle `S = A s` of the row. -/
abbrev S : Submodule A A := Ideal.span {R.s}

omit [IsArtinianRing A] in
theorem jac_mul_s : ∀ j ∈ Ring.jacobson A, j * R.s = 0 := by
  intro j hj
  by_contra hne
  obtain ⟨t, ht⟩ := exists_eq_mul_of_kasch R.hP R.loc R.hsg R.hsJ (x := j * R.s)
    (by rw [mul_assoc, R.hsg]) hne
  have hu : IsUnit (1 + (-t) * j) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hj (-t)
  have : (1 + (-t) * j) * R.s = 0 := by
    rw [add_mul, one_mul, neg_mul, neg_mul, mul_assoc, ← ht, add_neg_cancel]
  exact R.hs0 ((hu.mul_right_eq_zero).1 this)

theorem mem_S_iff {z : A} : z ∈ R.S ↔ z * R.g = z ∧ ∀ j ∈ Ring.jacobson A, j * z = 0 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
    refine ⟨by rw [mul_assoc, R.hsg], fun j hj => ?_⟩
    rw [← mul_assoc]
    exact R.jac_mul_s _ ((Ring.jacobson A).mul_mem_right a hj)
  · rintro ⟨hzg, hJ⟩
    have hzs : z ∈ Ring.socle A :=
      rightAnnihilatorIdeal_jacobson_le_socle A (show z ∈ rightAnnihilatorIdeal (Ring.jacobson A)
        from hJ)
    have := mul_mem_span_of_mem_socle R.hP R.loc R.hs0 R.hsg R.hsJ hzs
    rwa [hzg] at this

theorem mul_g {z : A} (hz : z ∈ R.S) : z * R.g = z := ((R.mem_S_iff).1 hz).1

theorem jac_mul {z : A} (hz : z ∈ R.S) : ∀ j ∈ Ring.jacobson A, j * z = 0 :=
  ((R.mem_S_iff).1 hz).2

theorem mul_jac {z : A} (hz : z ∈ R.S) : ∀ j ∈ Ring.jacobson A, z * j = 0 :=
  mul_jacobson_eq_zero R.hP R.loc R.hs0 R.hsg R.hsJ (R.mul_g hz) (R.jac_mul hz)

theorem s_mem_span {x : A} (hx : x ∈ R.S) (hx0 : x ≠ 0) : R.s ∈ Ideal.span {x} := by
  obtain ⟨t, ht⟩ := exists_eq_mul_of_kasch R.hP R.loc R.hsg R.hsJ (R.mul_g hx) hx0
  exact Ideal.mem_span_singleton'.2 ⟨t, ht.symm⟩

instance isSimpleModule : IsSimpleModule A R.S := by
  refine isSimpleModule_iff_isAtom.2 ⟨fun h => R.hs0 ?_, fun N hN => ?_⟩
  · have : R.s ∈ R.S := Ideal.mem_span_singleton_self _
    rwa [h, Submodule.mem_bot] at this
  · by_contra hne
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hsN : R.s ∈ N := (Ideal.span_le.2 (Set.singleton_subset_iff.2 hxN))
      (R.s_mem_span (hN.le hxN) hx0)
    exact hN.not_ge (Ideal.span_le.2 (Set.singleton_subset_iff.2 hsN))

/-- `D = End_A(S)`. -/
abbrev D := Module.End A R.S

noncomputable instance : DivisionRing R.D := by classical exact Module.End.instDivisionRing

theorem ext_of_eval {v : R.S} (hv : v ≠ 0) {δ δ' : R.D} (h : δ v = δ' v) : δ = δ' := by
  obtain ⟨-, hsurj⟩ := (isSimpleModule_iff_toSpanSingleton_surjective).1 R.isSimpleModule
  ext x
  obtain ⟨a, rfl⟩ := hsurj v hv x
  simp only [LinearMap.toSpanSingleton_apply, map_smul, h]

/-- `S`'s `ε`-part is one-dimensional over `Δ`. -/
theorem exists_eval_eq {ε : A} (hε : IsLocalIdempotent ε) {v t : R.S} (hv : v ≠ 0)
    (hεv : ε * (v : A) = v) (hεt : ε * (t : A) = t) : ∃ δ : R.D, δ v = t := by
  obtain ⟨-, hsurj⟩ := (isSimpleModule_iff_toSpanSingleton_surjective).1 R.isSimpleModule
  let φv := LinearMap.toSpanSingleton A R.S v
  let φt := LinearMap.toSpanSingleton A R.S t
  have hφv : Function.Surjective φv := hsurj v hv
  have hker : LinearMap.ker φv ≤ LinearMap.ker φt := by
    intro a ha
    have ha' : a * (v : A) = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 ha); simpa [φv] using this
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    simp only [φt, LinearMap.toSpanSingleton_apply, Submodule.coe_smul, smul_eq_mul,
      Submodule.coe_zero]
    by_cases haε : a * ε ∈ Ring.jacobson A
    · rw [← hεt, ← mul_assoc]; exact R.jac_mul t.property _ haε
    · obtain ⟨t', ht'⟩ := SemiprimaryINDual.exists_mul_eq_left hε haε
      exfalso; apply hv; apply Subtype.ext
      rw [Submodule.coe_zero, ← hεv, ← ht', mul_assoc, mul_assoc, hεv, ha', mul_zero]
  refine ⟨(LinearMap.ker φv).liftQ φt hker ∘ₗ
    (φv.quotKerEquivOfSurjective hφv).symm.toLinearMap, ?_⟩
  have hv1 : v = φv 1 := by simp [φv]
  have : (φv.quotKerEquivOfSurjective hφv).symm (φv 1) = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv1, this, Submodule.liftQ_apply]
  simp [φt]

/-- Right multiplication by `z` (`z g = z`) as an element of `Δ`. -/
def ρ (z : A) (hz : z * R.g = z) : R.D where
  toFun t := ⟨t * z, (R.mem_S_iff).2 ⟨by rw [mul_assoc, hz], fun j hj => by
    rw [← mul_assoc, R.jac_mul t.property j hj, zero_mul]⟩⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' a x := Subtype.ext (by simp [mul_assoc])

@[simp] theorem ρ_apply (z : A) (hz : z * R.g = z) (t : R.S) : (R.ρ z hz t : A) = t * z := rfl

/-- The image `E` of `g A g` in `Δ` (acting by right multiplication), a division subring. -/
def E : DivSub R.D where
  carrier := {δ | ∃ z : A, z * R.g = z ∧ ∀ t : R.S, (δ t : A) = t * z}
  zero_mem' := ⟨0, zero_mul _, fun t => by simp⟩
  one_mem' := ⟨R.g, R.loc.isIdempotentElem.eq, fun t => (R.mul_g t.property).symm⟩
  add_mem' := by
    rintro δ δ' ⟨z, hz, h⟩ ⟨z', hz', h'⟩
    exact ⟨z + z', by rw [add_mul, hz, hz'], fun t => by simp [h, h', mul_add]⟩
  neg_mem' := by
    rintro δ ⟨z, hz, h⟩
    exact ⟨-z, by rw [neg_mul, hz], fun t => by simp [h]⟩
  mul_mem' := by
    rintro δ δ' ⟨z, hz, h⟩ ⟨z', hz', h'⟩
    exact ⟨z' * z, by rw [mul_assoc, hz], fun t => by
      rw [mul_apply_eq_comp, h, h', mul_assoc]⟩
  inv_mem' := by
    rintro δ ⟨z, hz, h⟩
    by_cases hδ : δ = 0
    · rw [hδ, inv_zero]; exact ⟨0, zero_mul _, fun t => by simp⟩
    have hgz : R.g * z ∉ Ring.jacobson A := by
      intro hJ
      apply hδ
      ext t
      rw [h, ← R.mul_g t.property, mul_assoc, R.mul_jac t.property _ hJ]
      rfl
    obtain ⟨w, hw⟩ := SemiprimaryINDual.exists_mul_eq_right R.loc hgz
    have hwg : w * R.g * R.g = w * R.g := by rw [mul_assoc, R.loc.isIdempotentElem.eq]
    have hinv : R.ρ (w * R.g) hwg * δ = 1 := by
      ext t
      simp only [mul_apply_eq_comp, ρ_apply, h, one_apply_eq_self]
      conv_lhs => rw [← R.mul_g t.property]
      rw [show (t : A) * R.g * z * (w * R.g) = t * (R.g * z * w) * R.g by noncomm_ring, hw,
        mul_assoc, R.loc.isIdempotentElem.eq, R.mul_g t.property]
    rw [inv_eq_of_mul_eq_one_left hinv]
    exact ⟨w * R.g, hwg, fun t => rfl⟩

theorem mem_E {δ : R.D} : δ ∈ R.E ↔ ∃ z : A, z * R.g = z ∧ ∀ t : R.S, (δ t : A) = t * z :=
  Iff.rfl

/-- The generator `s` as an element of `S`. -/
def s' : R.S := ⟨R.s, Ideal.mem_span_singleton_self _⟩

omit [IsArtinianRing A] in
theorem s'_ne : R.s' ≠ 0 := fun h => R.hs0 (congrArg Subtype.val h)

/-- `Δ` is finite-dimensional over `E` when `A` is right Noetherian: `E`-subspaces `U` of `Δ`
embed into right ideals via `U ↦ U(s) A`. -/
theorem finite_E [IsNoetherianRing Aᵐᵒᵖ] : Module.Finite R.E R.D := by
  let Φ : Submodule R.E R.D → Ideal Aᵐᵒᵖ := fun U =>
    Ideal.span ((fun δ : R.D => op ((δ R.s' : A))) '' U)
  have key : ∀ U : Submodule R.E R.D, ∀ δ : R.D, op ((δ R.s' : A)) ∈ Φ U → δ ∈ U := by
    intro U δ hδ
    have P : ∀ x ∈ Φ U, ∀ b : A, ∃ δ' ∈ U, x.unop * (b * R.g) = (δ' R.s' : A) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨δ₀, hδ₀, rfl⟩ := hx
        intro b
        have hz : R.g * b * R.g * R.g = R.g * b * R.g := by
          rw [mul_assoc, R.loc.isIdempotentElem.eq]
        let e : R.E := ⟨R.ρ _ hz, _, hz, fun t => rfl⟩
        refine ⟨e • δ₀, U.smul_mem e hδ₀, ?_⟩
        change (δ₀ R.s' : A) * (b * R.g) = (δ₀ R.s' : A) * (R.g * b * R.g)
        conv_rhs => rw [← mul_assoc, ← mul_assoc, R.mul_g (δ₀ R.s').property, mul_assoc]
      | zero => intro b; exact ⟨0, U.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        intro b
        obtain ⟨δ₁, h₁, e₁⟩ := hx b
        obtain ⟨δ₂, h₂, e₂⟩ := hy b
        exact ⟨δ₁ + δ₂, U.add_mem h₁ h₂, by simp [add_mul, e₁, e₂]⟩
      | smul a x _ hx =>
        intro b
        obtain ⟨δ', h', e'⟩ := hx (a.unop * b)
        refine ⟨δ', h', ?_⟩
        rw [← e', smul_eq_mul, unop_mul]; noncomm_ring
    obtain ⟨δ', h', e'⟩ := P _ hδ 1
    rw [unop_op, one_mul, R.mul_g (δ R.s').property] at e'
    have : δ = δ' := R.ext_of_eval R.s'_ne (Subtype.ext e')
    exact this ▸ h'
  have hmono : StrictMono Φ := by
    intro U U' hlt
    refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono hlt.le)) fun heq => hlt.not_ge ?_
    intro δ hδ
    exact key U δ (heq ▸ Ideal.subset_span ⟨δ, hδ, rfl⟩)
  have : WellFoundedGT (Submodule R.E R.D) := hmono.wellFoundedGT
  have : IsNoetherian R.E R.D := isNoetherian_iff.2 this
  infer_instance

end Row

end Row

section Main

open PInjCS

variable {A : Type u} [Ring A] [IsArtinianRing A]

local notation "J" => Ring.jacobson A

/-- Nakayama for the nilpotent `J`: `X ≤ Y + J X` forces `X ≤ Y`. -/
theorem le_of_le_sup_jac {X Y : Submodule A A} (h : X ≤ Y ⊔ J * X) : X ≤ Y := by
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hY : ∀ I : Ideal A, I * Y ≤ Y := fun I => Submodule.mul_le.2 fun i _ y hy => Y.smul_mem i hy
  have key : ∀ n : ℕ, X ≤ Y ⊔ J ^ n * X := by
    intro n
    induction n with
    | zero => rw [Submodule.pow_zero, Submodule.one_mul]; exact le_sup_right
    | succ n ih =>
      calc X ≤ Y ⊔ J ^ n * X := ih
        _ ≤ Y ⊔ J ^ n * (Y ⊔ J * X) :=
          sup_le_sup_left (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (h hb)) _
        _ = Y ⊔ (J ^ n * Y ⊔ J ^ (n + 1) * X) := by rw [Submodule.mul_sup, Submodule.pow_succ, mul_assoc]
        _ ≤ Y ⊔ J ^ (n + 1) * X :=
          sup_le le_sup_left (sup_le (le_sup_of_le_left (hY _)) le_sup_right)
  have := key m
  rwa [hm, zero_mul, Submodule.zero_eq_bot, sup_bot_eq] at this

variable [IsArtinianRing Aᵐᵒᵖ] {ι : Type*} [Fintype ι] {ε : ι → A}

/-- **Socle step of the extension property** (mirrored): a map `X → S_k` killing `J X` is right
multiplication, given the extension property for all smaller `X' < X`. -/
theorem core_soc (h95 : P_95.right A) (h51 : P_51 A) (hε : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ k, IsLocalIdempotent (ε k)) {i k : ι} (hik : k ≠ i)
    (X : Submodule A A) (hXe : ∀ x ∈ X, x * ε i = x)
    (IH : ∀ X' < X, ∀ ψ : X' →ₗ[A] A, (∀ x, ψ x * ε k = ψ x) → ∃ y, ∀ x, ψ x = (x : A) * y)
    (ψ : X →ₗ[A] A) (hψg : ∀ x, ψ x * ε k = ψ x) (hψJ : ∀ x : X, (x : A) ∈ J * X → ψ x = 0) :
    ∃ y, ∀ x, ψ x = (x : A) * y := by
  classical
  have hP := rPInj_of_P_95_right h95
  obtain ⟨s, hs0, hsg, hsJ⟩ := kasch_data h95 (hloc k)
  let R : Row A := ⟨ε k, s, hP, hloc k, hs0, hsg, hsJ⟩
  have : IsSimpleModule A R.S := R.isSimpleModule
  have hJX : J * X ≤ X := Submodule.mul_le.2 fun j _ x hx => X.smul_mem j hx
  have hψS : ∀ x, ψ x ∈ R.S := fun x => (R.mem_S_iff).2 ⟨hψg x, fun j hj => by
    rw [← smul_eq_mul, ← map_smul]
    exact hψJ _ (Submodule.mul_mem_mul hj x.property)⟩
  let ψS : X →ₗ[A] R.S := LinearMap.codRestrict R.S ψ hψS
  obtain ⟨K, _, _, _⟩ := exists_field_end h51 R.S
  have := R.finite_E
  -- generators `y (x, k') = ε k' x`
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian X
  have hyX : ∀ l : G × ι, ε l.2 * (l.1 : A) ∈ X := fun l =>
    X.smul_mem _ (hG ▸ Submodule.subset_span l.1.property)
  let y : G × ι → X := fun l => ⟨_, hyX l⟩
  have hεφ : ∀ (φ : X →ₗ[A] R.S) (l : G × ι), ε l.2 * (φ (y l) : A) = φ (y l) := by
    intro φ l
    have : y l = ε l.2 • y l := Subtype.ext (by
      change ε l.2 * l.1 = ε l.2 * (ε l.2 * l.1); rw [← mul_assoc, (hε.idem l.2).eq])
    conv_rhs => rw [this, map_smul]
    rfl
  let Good : ι → Prop := fun k' => ∃ v : R.S, v ≠ 0 ∧ ε k' * (v : A) = v
  have hcoef : ∀ (l : G × ι) (φ : X →ₗ[A] R.S) (hg : Good l.2), ∃ δ : R.D, δ hg.choose = φ (y l) :=
    fun l φ hg => R.exists_eval_eq (hloc l.2) hg.choose_spec.1 hg.choose_spec.2 (hεφ φ l)
  let c : G × ι → (X →ₗ[A] R.S) → R.D := fun l φ =>
    if hg : Good l.2 then (hcoef l φ hg).choose else 0
  have hc_good : ∀ l φ (hg : Good l.2), c l φ hg.choose = φ (y l) := by
    intro l φ hg; simp only [c, hg, ↓reduceDIte]; exact (hcoef l φ hg).choose_spec
  have hc_bad : ∀ l, ¬ Good l.2 → ∀ φ, c l φ = 0 := fun l hg φ => by simp only [c, hg, ↓reduceDIte]
  have hφ_bad : ∀ l, ¬ Good l.2 → ∀ φ : X →ₗ[A] R.S, φ (y l) = 0 := by
    intro l hg φ
    by_contra hne
    exact hg ⟨φ (y l), hne, hεφ φ l⟩
  have hc_add : ∀ l φ φ', c l (φ + φ') = c l φ + c l φ' := by
    intro l φ φ'
    by_cases hg : Good l.2
    · refine R.ext_of_eval hg.choose_spec.1 ?_
      rw [hc_good, LinearMap.add_apply, LinearMap.add_apply, hc_good, hc_good]
    · rw [hc_bad l hg, hc_bad l hg, hc_bad l hg, add_zero]
  have hc_smul : ∀ l (δ : R.D) φ, c l (δ • φ) = δ * c l φ := by
    intro l δ φ
    by_cases hg : Good l.2
    · refine R.ext_of_eval hg.choose_spec.1 ?_
      rw [hc_good, mul_apply_eq_comp, hc_good, LinearMap.smul_apply]; rfl
    · rw [hc_bad l hg, hc_bad l hg, mul_zero]
  have hc_zero : ∀ l, c l 0 = 0 := fun l => by
    have := hc_smul l 0 0; rwa [zero_smul, zero_mul] at this
  -- `c` separates maps
  have hc_inj : ∀ φ φ' : X →ₗ[A] R.S, (∀ l, c l φ = c l φ') → φ = φ' := by
    intro φ φ' h
    have hyl : ∀ l, φ (y l) = φ' (y l) := by
      intro l
      by_cases hg : Good l.2
      · rw [← hc_good l φ hg, ← hc_good l φ' hg, h l]
      · rw [hφ_bad l hg, hφ_bad l hg]
    have hgen : ∀ x ∈ G, ∀ hx : x ∈ X, φ ⟨x, hx⟩ = φ' ⟨x, hx⟩ := by
      intro x hxG hx
      have hsum : (⟨x, hx⟩ : X) = ∑ k', y (⟨x, hxG⟩, k') := by
        apply Subtype.ext
        simp only [y, Submodule.coe_sum]
        rw [← Finset.sum_mul, hε.complete, one_mul]
      rw [hsum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun k' _ => hyl _
    ext ⟨x, hx⟩
    have hx' : x ∈ Submodule.span A (G : Set A) := hG.symm ▸ hx
    induction hx' using Submodule.span_induction with
    | mem x hxG => exact congrArg Subtype.val (hgen x hxG hx)
    | zero =>
      have h0 : (⟨0, hx⟩ : X) = 0 := rfl
      rw [h0, map_zero, map_zero]
    | add a b ha hb iha ihb =>
      have hsplit : (⟨a + b, hx⟩ : X) = ⟨a, hG ▸ ha⟩ + ⟨b, hG ▸ hb⟩ := rfl
      rw [hsplit, map_add, map_add, Submodule.coe_add, Submodule.coe_add, iha, ihb]
    | smul r a ha iha =>
      have hsplit : (⟨r • a, hx⟩ : X) = r • ⟨a, hG ▸ ha⟩ := rfl
      rw [hsplit, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, iha]
  -- realized maps
  let Real : (X →ₗ[A] R.S) → Prop := fun φ =>
    (∃ z : A, ∀ x : X, (φ x : A) = x * z) ∧ ∀ x : X, (x : A) ∈ J * X → φ x = 0
  let W : Submodule R.E (G × ι → R.D) :=
    { carrier := {w | ∃ φ, Real φ ∧ (fun l => c l φ) = w}
      add_mem' := by
        rintro _ _ ⟨φ, ⟨⟨z, hz⟩, hJ⟩, rfl⟩ ⟨φ', ⟨⟨z', hz'⟩, hJ'⟩, rfl⟩
        refine ⟨φ + φ', ⟨⟨z + z', fun x => ?_⟩, fun x hx => ?_⟩, funext fun l => hc_add l φ φ'⟩
        · simp [hz, hz', mul_add]
        · rw [LinearMap.add_apply, hJ x hx, hJ' x hx, add_zero]
      zero_mem' := ⟨0, ⟨⟨0, fun x => by simp⟩, fun x _ => rfl⟩, funext fun l => hc_zero l⟩
      smul_mem' := by
        rintro e _ ⟨φ, ⟨⟨z, hz⟩, hJ⟩, rfl⟩
        obtain ⟨ze, -, hze⟩ := (R.mem_E).1 e.property
        refine ⟨(e : R.D) • φ, ⟨⟨z * ze, fun x => ?_⟩, fun x hx => ?_⟩, funext fun l => ?_⟩
        · rw [LinearMap.smul_apply]; change ((e : R.D) (φ x) : A) = _
          rw [hze, hz, mul_assoc]
        · rw [LinearMap.smul_apply, hJ x hx, smul_zero]
        · rw [hc_smul]; rfl }
  -- CE in ring form
  have hCE : ∀ ψ' : X →ₗ[A] R.S, (∀ x : X, (x : A) ∈ J * X → ψ' x = 0) → ∀ u : X,
      ∃ φ, Real φ ∧ φ u = ψ' u := by
    intro ψ' hψ'J u
    let X' : Submodule A A := Submodule.span A {(u : A)} ⊔ J * X
    have hX'le : X' ≤ X := sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 u.property)) hJX
    by_cases hlt : X' < X
    · obtain ⟨z, hz⟩ := IH X' hlt (R.S.subtype ∘ₗ ψ' ∘ₗ Submodule.inclusion hX'le)
        fun x => R.mul_g (ψ' _).property
      have hz' : ∀ (x : A) (hx : x ∈ X'), x * z = ψ' ⟨x, hX'le hx⟩ := fun x hx => (hz ⟨x, hx⟩).symm
      have hmem : ∀ x : X, (x : A) * (z * ε k) ∈ R.S := fun x => (R.mem_S_iff).2
        ⟨by rw [mul_assoc, mul_assoc, (hε.idem k).eq], fun j hj => by
          have hjx : j * x ∈ X' := le_sup_right (a := Submodule.span A {(u : A)})
            (Submodule.mul_mem_mul hj x.property)
          rw [← mul_assoc, ← mul_assoc, hz' _ hjx, hψ'J _ (Submodule.mul_mem_mul hj x.property)]
          simp⟩
      refine ⟨LinearMap.codRestrict R.S (LinearMap.toSpanSingleton A A (z * ε k) ∘ₗ X.subtype)
        hmem, ⟨⟨z * ε k, fun x => rfl⟩, fun x hx => Subtype.ext ?_⟩, Subtype.ext ?_⟩
      · change (x : A) * (z * ε k) = 0
        rw [← mul_assoc, hz' _ (le_sup_right (a := Submodule.span A {(u : A)}) hx)]
        have : (⟨(x : A), hX'le (le_sup_right (a := Submodule.span A {(u : A)}) hx)⟩ : X) = x :=
          rfl
        rw [this, hψ'J x hx]; simp
      · change (u : A) * (z * ε k) = ψ' u
        have hu : (u : A) ∈ X' := le_sup_left (b := J * X) (Submodule.mem_span_singleton_self _)
        rw [← mul_assoc, hz' _ hu]
        exact R.mul_g (ψ' u).property
    · have hXeq : X ≤ X' := fun x hx => by
        by_contra hnot
        exact hlt (lt_of_le_of_ne hX'le fun h => hnot (h ▸ hx))
      have hXu : X ≤ Submodule.span A {(u : A)} := le_of_le_sup_jac hXeq
      obtain ⟨z, hz⟩ := exists_eq_mul_of_ob hP (e := ε i) (c := (u : A)) (d := (ψ' u : A))
        (hXe _ u.property)
        (by rw [← R.mul_g (ψ' u).property, mul_assoc]; change _ * (ε k * ε i) = 0
            rw [hε.ortho hik, mul_zero])
        (fun a ha => by
          have h0 : a • u = 0 := Subtype.ext ha
          have := congrArg Subtype.val (map_smul ψ' a u)
          rw [h0, map_zero] at this
          exact this.symm)
        (fun w hw => by
          have hgw : ε k * w ∉ J := fun hJ => hw (by
            rw [← R.mul_g (ψ' u).property, mul_assoc, R.mul_jac (ψ' u).property _ hJ])
          obtain ⟨t, ht⟩ := SemiprimaryINDual.exists_mul_eq_right (hloc k) hgw
          refine ⟨t, ?_⟩
          calc (ψ' u : A) * w * t = (ψ' u : A) * ε k * w * t := by rw [R.mul_g (ψ' u).property]
            _ = (ψ' u : A) * (ε k * w * t) := by simp only [mul_assoc]
            _ = ψ' u := by rw [ht, R.mul_g (ψ' u).property])
      refine ⟨ψ', ⟨⟨z, fun x => ?_⟩, hψ'J⟩, rfl⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hXu x.property)
      have hx : x = a • u := Subtype.ext ha.symm
      rw [hx, map_smul, Submodule.coe_smul, smul_eq_mul, hz, Submodule.coe_smul, smul_eq_mul,
        mul_assoc]
  -- evaluation identity
  have hEV : ∀ d : G × ι → R.D, ∃ u : X, ∀ φ : X →ₗ[A] R.S,
      (∑ l, c l φ * d l) R.s' = φ u := by
    intro d
    have hl : ∀ l, ∃ a : A, ∀ φ : X →ₗ[A] R.S, (c l φ * d l) R.s' = φ (a • y l) := by
      intro l
      by_cases hg : Good l.2
      · obtain ⟨-, hsurj⟩ := (isSimpleModule_iff_toSpanSingleton_surjective).1 R.isSimpleModule
        obtain ⟨a, ha⟩ := hsurj _ hg.choose_spec.1 (d l R.s')
        refine ⟨a, fun φ => ?_⟩
        rw [mul_apply_eq_comp, ← ha, LinearMap.toSpanSingleton_apply, map_smul, hc_good,
          map_smul]
      · exact ⟨0, fun φ => by rw [hc_bad l hg, zero_mul, zero_smul, map_zero]; rfl⟩
    choose a ha using hl
    refine ⟨∑ l, a l • y l, fun φ => ?_⟩
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => ha l φ
  -- apply the linear algebra
  have hmem : (fun l => c l ψS) ∈ W := by
    refine mem_of_ce K R.E W _ fun d hd δ => ?_
    obtain ⟨u, hu⟩ := hEV d
    set δ₁ := ∑ l, c l ψS * d l with hδ₁
    let ψ' : X →ₗ[A] R.S := (δ * δ₁⁻¹) • ψS
    have hψ'J : ∀ x : X, (x : A) ∈ J * X → ψ' x = 0 := fun x hx => by
      rw [LinearMap.smul_apply]
      have : ψS x = 0 := Subtype.ext (hψJ x hx)
      rw [this, smul_zero]
    obtain ⟨φ, hφ, hφu⟩ := hCE ψ' hψ'J u
    refine ⟨_, ⟨φ, hφ, rfl⟩, R.ext_of_eval R.s'_ne ?_⟩
    rw [hu φ, hφu, LinearMap.smul_apply, ← hu ψS, ← hδ₁]
    change (δ * δ₁⁻¹) (δ₁ R.s') = δ R.s'
    rw [← mul_apply_eq_comp (δ * δ₁⁻¹), mul_assoc, inv_mul_cancel₀ hd, mul_one]
  obtain ⟨φ, ⟨⟨z, hz⟩, -⟩, hφc⟩ := hmem
  have hφ : φ = ψS := hc_inj φ ψS fun l => congrFun hφc l
  refine ⟨z, fun x => ?_⟩
  rw [← hz x, hφ]
  rfl

/-- **Extension property** (mirrored), by well-founded induction on `X ≤ A εᵢ`: every map
`X → A ε_k` (`k ≠ i`) is right multiplication. -/
theorem core (h95 : P_95.right A) (h51 : P_51 A) (hε : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ k, IsLocalIdempotent (ε k)) {i k : ι} (hik : k ≠ i) :
    ∀ X : Submodule A A, (∀ x ∈ X, x * ε i = x) → ∀ ψ : X →ₗ[A] A,
      (∀ x, ψ x * ε k = ψ x) → ∃ y, ∀ x, ψ x = (x : A) * y := by
  intro X
  induction X using WellFoundedLT.induction with
  | _ X IH =>
  intro hXe ψ hψ
  have hJX : J * X ≤ X := Submodule.mul_le.2 fun j _ x hx => X.smul_mem j hx
  by_cases hX : J * X = X
  · have hbot : X ≤ ⊥ := le_of_le_sup_jac (by rw [bot_sup_eq, hX])
    refine ⟨0, fun x => ?_⟩
    have : x = 0 := Subtype.ext ((Submodule.mem_bot A).1 (hbot x.property))
    rw [this, map_zero, Submodule.coe_zero, zero_mul]
  have hlt : J * X < X := lt_of_le_of_ne hJX hX
  obtain ⟨y₀, hy₀⟩ := IH _ hlt (fun x hx => hXe x (hJX hx)) (ψ ∘ₗ Submodule.inclusion hJX)
    fun x => hψ _
  let ψ₁ : X →ₗ[A] A := ψ - LinearMap.toSpanSingleton A A (y₀ * ε k) ∘ₗ X.subtype
  have hψ₁ : ∀ x, ψ₁ x = ψ x - (x : A) * (y₀ * ε k) := fun _ => rfl
  obtain ⟨y₁, hy₁⟩ := core_soc h95 h51 hε hloc hik X hXe
    (fun X' hX' => IH X' hX' fun x hx => hXe x (hX'.le hx)) ψ₁
    (fun x => by rw [hψ₁, sub_mul, hψ, mul_assoc, mul_assoc, (hε.idem k).eq])
    (fun x hx => by
      rw [hψ₁, ← hψ, ← mul_assoc, ← sub_mul]
      have := hy₀ ⟨x, hx⟩
      change ψ x = (x : A) * y₀ at this
      rw [this, sub_self, zero_mul])
  refine ⟨y₀ * ε k + y₁, fun x => ?_⟩
  have := hy₁ x
  rw [hψ₁, sub_eq_iff_eq_add] at this
  rw [this, mul_add, add_comm]

/-- **Every row has the extension property** in an Artinian, right P-injective PI ring. -/
theorem extProp_of_family (h95 : P_95.right A) (h51 : P_51 A)
    (hε : CompleteOrthogonalIdempotents ε) (hloc : ∀ k, IsLocalIdempotent (ε k)) (i : ι) :
    ExtProp (ε i) := by
  classical
  intro N _ _ p f hp hk hf
  have hker : LinearMap.ker p ≤ LinearMap.ker f := fun n hn => hk n hn
  let ψ : LinearMap.range p →ₗ[A] A :=
    (LinearMap.ker p).liftQ f hker ∘ₗ p.quotKerEquivRange.symm.toLinearMap
  have hψ : ∀ n, ψ ⟨p n, LinearMap.mem_range_self p n⟩ = f n := by
    intro n
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
  have hXe : ∀ x ∈ LinearMap.range p, x * ε i = x := by
    rintro _ ⟨n, rfl⟩; exact hp n
  have hy : ∀ k, ∃ y, ∀ n, f n * ε k = p n * y := by
    intro k
    by_cases hik : k = i
    · subst hik; exact ⟨0, fun n => by rw [hf, mul_zero]⟩
    · obtain ⟨y, hy⟩ := core h95 h51 hε hloc hik (LinearMap.range p) hXe
        (LinearMap.toSpanSingleton A A (ε k) ∘ₗ ψ)
        (fun x => by
          simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]
          rw [mul_assoc, (hε.idem k).eq])
      refine ⟨y, fun n => ?_⟩
      have := hy ⟨p n, LinearMap.mem_range_self p n⟩
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, hψ] at this
      exact this
  choose y hy using hy
  refine ⟨∑ k, y k, fun n => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => hy k n, ← Finset.mul_sum, hε.complete,
    mul_one]

end Main

end PInjCSPI

end DartLean
