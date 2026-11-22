module

public import DartLean.Slop.SkewMonoidField.GenericExtension

@[expose] public section

/-! # One step of the chain: solving every consistent system over `F` at once

Let `F` be an `M`-field and `R = R(F)`. A *system* over `F` is an `R`-submodule
`K ⊆ R ⊕ F` with `K ∩ (0 ⊕ F) = 0`. The amalgam of all
`N_K = (R ⊕ F)/K` over `F` is `N = ((Sys →₀ R) ⊕ F) / Σ_K K`, which still contains `F`
(`comp_mem`: `(single K r, f) ∈ Σ K ⟹ (r, f) ∈ K`). The relative generic extension
(`GenericExtension`) embeds `N/t(N)` in an `M`-field `F' = stepField F M` (`σ = stepσ`). Writing
`g_K` for the image of the generator of the `K`-th copy of `R`:

* `step_solves`: `σ_*(r) • g_K + σ f = 0` for all `(r, f) ∈ K` (so `g_K` solves the system), and
  `g_K ≠ 0` as soon as some `(m, 0) ∉ K` with `m ∈ S₀`.

Amalgamating all systems (not only countable ones) is simpler, and the cardinality of `F_∞`
is not needed. The quotient by `t` is absorbed into `GenericExtension.phi_eq_zero_iff`
(`ker φ = t(N)`).
-/

open SkewMonoidAlgebra

namespace DartLean

namespace SkewMonoidField

namespace Step

universe u

variable (F : Type u) [Field F] (M : Type u) [Monoid M] [MulSemiringAction M F]

/-- Systems over `F`: submodules `K ⊆ R(F) ⊕ F` with `K ∩ (0 ⊕ F) = 0`. -/
def Sys : Type u :=
  {K : Submodule (SkewMonoidAlgebra F M) (SkewMonoidAlgebra F M × Can F M) //
    ∀ f : Can F M, ((0 : SkewMonoidAlgebra F M), f) ∈ K → f = 0}

/-- The free module `(Sys →₀ R) ⊕ F`. -/
abbrev P : Type u := (Sys F M →₀ SkewMonoidAlgebra F M) × Can F M

variable {F M} in
/-- The `K`-th copy of `R ⊕ F` inside `P`. -/
noncomputable def inj (K : Sys F M) :
    SkewMonoidAlgebra F M × Can F M →ₗ[SkewMonoidAlgebra F M] P F M :=
  (Finsupp.lsingle K).prodMap LinearMap.id

/-- `Σ_K K ⊆ P`. -/
noncomputable def Qsub : Submodule (SkewMonoidAlgebra F M) (P F M) :=
  ⨆ K : Sys F M, K.val.map (inj K)

variable {F M} in
/-- The invariant of elements of `Σ_K K`. -/
theorem qsub_inv {x : P F M} (hx : x ∈ Qsub F M) :
    ∃ c : Sys F M →₀ Can F M, (∀ K, (x.1 K, c K) ∈ K.val) ∧ x.2 = c.sum (fun _ g => g) := by
  classical
  refine Submodule.iSup_induction (motive := fun x : P F M => ∃ c : Sys F M →₀ Can F M,
    (∀ K, (x.1 K, c K) ∈ K.val) ∧ x.2 = c.sum (fun _ g => g)) _ hx ?_ ?_ ?_
  · intro K x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨Finsupp.single K y.2, fun K' => ?_, ?_⟩
    · by_cases h : K' = K
      · subst h; simpa [inj] using hy
      · rw [show (((inj K y).1 K', (Finsupp.single K y.2) K') : SkewMonoidAlgebra F M × Can F M) = 0 by
          ext <;> simp [inj, Ne.symm h]]
        exact K'.val.zero_mem
    · simp [inj]
  · exact ⟨0, fun K => by
      simpa only [Prod.fst_zero, Finsupp.coe_zero, Pi.zero_apply, Prod.mk_zero_zero] using
        K.val.zero_mem, by simp⟩
  · intro x y hx hy
    obtain ⟨c, hc, hc2⟩ := hx
    obtain ⟨c', hc', hc2'⟩ := hy
    refine ⟨c + c', fun K => ?_, ?_⟩
    · simpa using K.val.add_mem (hc K) (hc' K)
    · rw [Prod.snd_add, hc2, hc2', Finsupp.sum_add_index'] <;> simp

variable {F M} in
/-- **Components**: `(single K r, f) ∈ Σ K ⟹ (r, f) ∈ K` (so `N` contains `F`). -/
theorem comp_mem (K : Sys F M) (r : SkewMonoidAlgebra F M) (f : Can F M)
    (h : ((Finsupp.single K r : Sys F M →₀ SkewMonoidAlgebra F M), f) ∈ Qsub F M) :
    (r, f) ∈ K.val := by
  classical
  obtain ⟨c, hc, hc2⟩ := qsub_inv h
  have hoff : ∀ K', K' ≠ K → c K' = 0 := fun K' hK' =>
    K'.property _ (by simpa [Finsupp.single_apply, Ne.symm hK'] using hc K')
  have : c.sum (fun _ g => g) = c K := by
    rw [Finsupp.sum_eq_single K (fun K' _ hK' => hoff K' hK') (fun _ => rfl)]
  have hf : f = c K := by simpa [this] using hc2
  simpa [hf] using hc K

/-- The amalgam `N = P / Σ K`. -/
def Nmod : Type u := P F M ⧸ Qsub F M

noncomputable instance : AddCommGroup (Nmod F M) := inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance : Module (SkewMonoidAlgebra F M) (Nmod F M) :=
  inferInstanceAs (Module _ (_ ⧸ _))

/-- The `F`-vector space structure of `N` (via `single 1`). -/
noncomputable instance : Module F (Nmod F M) :=
  Module.compHom _ (singleOneRingHom : F →+* SkewMonoidAlgebra F M)

variable {F M} in
/-- The quotient map `P → N`. -/
noncomputable def mk : P F M →ₗ[SkewMonoidAlgebra F M] Nmod F M := (Qsub F M).mkQ

variable {F M} in
theorem mk_eq_zero_iff (x : P F M) : mk x = 0 ↔ x ∈ Qsub F M :=
  Submodule.Quotient.mk_eq_zero _

theorem hF (f : F) (n : Nmod F M) :
    (single 1 f : SkewMonoidAlgebra F M) • n = f • n := rfl

/-- `F ↪ N`. -/
noncomputable def ι : Can F M →ₗ[SkewMonoidAlgebra F M] Nmod F M :=
  mk ∘ₗ LinearMap.inr (SkewMonoidAlgebra F M) _ (Can F M)

theorem ι_injective : Function.Injective (ι F M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hmem : ((0 : Sys F M →₀ SkewMonoidAlgebra F M), f) ∈ Qsub F M :=
    (mk_eq_zero_iff _).mp hf
  obtain ⟨c, hc, hc2⟩ := qsub_inv hmem
  have hc0 : ∀ K, c K = 0 := fun K => K.property _ (by simpa using hc K)
  have : c = 0 := Finsupp.ext hc0
  simpa [this] using hc2

theorem ι_one_ne_zero : ι F M (Can.equiv F M 1) ≠ 0 := fun h =>
  one_ne_zero ((Can.equiv F M).injective
    ((ι_injective F M) (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))

variable [S0Ideal M] [LeftSimpleS0 M] [CommonLeftIdentity M]

/-- A fixed element of `S₀`. -/
noncomputable def m₀ : M := (exists_ne_one (M := M)).choose

omit [S0Ideal M] [LeftSimpleS0 M] in
theorem m₀_ne_one : m₀ M ≠ 1 := (exists_ne_one (M := M)).choose_spec

/-- **The next field** `F' ⊇ F` (one successor step). -/
def stepField : Type u :=
  GenericExtension.Ext (ι F M) (ι_one_ne_zero F M) (m₀ M)

noncomputable instance : Field (stepField F M) :=
  inferInstanceAs (Field (GenericExtension.Ext _ _ _))

noncomputable instance : MulSemiringAction M (stepField F M) :=
  GenericExtension.extAction (hF F M) (ι F M) (ι_one_ne_zero F M) (m₀ M) (m₀_ne_one M)

/-- `σ : F → F'`. -/
noncomputable def stepσ : F →+* stepField F M :=
  GenericExtension.sigma (ι F M) (ι_one_ne_zero F M) (m₀ M)

theorem stepσ_smul (m : M) (f : F) : stepσ F M (m • f) = m • stepσ F M f :=
  GenericExtension.sigma_smul (hF F M) (ι F M) (ι_one_ne_zero F M) (m₀ M) (m₀_ne_one M) m f

/-- `φ : N → F'`. -/
noncomputable def stepφ : Nmod F M →+ stepField F M :=
  GenericExtension.phi (ι F M) (ι_one_ne_zero F M) (m₀ M)

theorem stepφ_smul (r : SkewMonoidAlgebra F M) (n : Nmod F M) :
    stepφ F M (r • n) = rAct (mapRingHom (stepσ F M) (stepσ_smul F M) r) (stepφ F M n) :=
  GenericExtension.phi_smul (hF F M) (ι F M) (ι_one_ne_zero F M) (m₀ M) (m₀_ne_one M) r n

omit [S0Ideal M] [LeftSimpleS0 M] in
theorem stepφ_ι (f : F) : stepφ F M (ι F M (Can.equiv F M f)) = stepσ F M f :=
  GenericExtension.phi_ι (hF F M) (ι F M) (ι_one_ne_zero F M) (m₀ M) f

omit [S0Ideal M] [LeftSimpleS0 M] in
theorem stepφ_eq_zero_iff (n : Nmod F M) :
    stepφ F M n = 0 ↔ (single (m₀ M) 1 : SkewMonoidAlgebra F M) • n = 0 :=
  GenericExtension.phi_eq_zero_iff (hF F M) (ι F M) (ι_one_ne_zero F M) (m₀ M) n

/-- **One step solves every system over `F`**. -/
theorem step_solves (K : Submodule (SkewMonoidAlgebra F M) (SkewMonoidAlgebra F M × Can F M))
    (hK : ∀ f : Can F M, ((0 : SkewMonoidAlgebra F M), f) ∈ K → f = 0) :
    ∃ g : stepField F M,
      (∀ (r : SkewMonoidAlgebra F M) (f : F), (r, Can.equiv F M f) ∈ K →
        rAct (mapRingHom (stepσ F M) (stepσ_smul F M) r) g + stepσ F M f = 0) ∧
      (∀ m : M, m ≠ 1 → ((single m 1 : SkewMonoidAlgebra F M), (0 : Can F M)) ∉ K → g ≠ 0) := by
  classical
  let KS : Sys F M := ⟨K, hK⟩
  let x : Nmod F M := mk (Finsupp.single KS 1, 0)
  refine ⟨stepφ F M x, fun r f hrf => ?_, fun m hm hmK hg => ?_⟩
  · have hmem : ((Finsupp.single KS r : Sys F M →₀ SkewMonoidAlgebra F M), Can.equiv F M f) ∈
        Qsub F M :=
      Submodule.mem_iSup_of_mem KS (Submodule.mem_map.mpr ⟨_, hrf, rfl⟩)
    have h0 : r • x + ι F M (Can.equiv F M f) = 0 := by
      have e : r • ((Finsupp.single KS 1, 0) : P F M) + (0, Can.equiv F M f) =
          (Finsupp.single KS r, Can.equiv F M f) := by
        rw [Prod.smul_mk, Prod.mk_add_mk, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero,
          add_zero, zero_add]
      have : r • x + ι F M (Can.equiv F M f) = mk (Finsupp.single KS r, Can.equiv F M f) := by
        rw [← e, map_add, LinearMap.map_smul]; rfl
      rw [this, mk_eq_zero_iff]
      exact hmem
    have := congrArg (stepφ F M) h0
    rwa [map_add, stepφ_smul, stepφ_ι, map_zero] at this
  · rw [stepφ_eq_zero_iff, ← GenericExtension.single_smul_eq_zero_iff (m₀ M) (m₀_ne_one M) hm]
      at hg
    apply hmK
    apply comp_mem KS
    have e : (single m 1 : SkewMonoidAlgebra F M) • ((Finsupp.single KS 1, 0) : P F M) =
        (Finsupp.single KS (single m 1), 0) := by
      rw [Prod.smul_mk, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero]
    rw [← mk_eq_zero_iff, ← e, LinearMap.map_smul]
    exact hg

end Step

end SkewMonoidField

end DartLean
