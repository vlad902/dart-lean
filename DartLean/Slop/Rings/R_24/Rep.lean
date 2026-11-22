module

public import DartLean.Slop.Rings.R_24.Def

@[expose] public section

open Pointwise

namespace DartLean

namespace R_24

/-! # Representations of `RING_000024`

`R_24 = 𝔽₂⟨x,y,z⟩/((SxS)² + (SyS)² + (SzS)² + SxyzS + SyzxS + SzxyS)` is presented by a relation
(`Rel.sq`) that quantifies over *all* `s` of the free algebra, so producing a homomorphism out of
it normally means characterising the image subalgebra.  `R_24.exists_lift` does that once and for
all: for a triple `g 0, g 1, g 2` in any `𝔽₂`-algebra `A`, the four *finite* checks

* `h4`  — every product of four generators vanishes,
* `hsq` — `gᵢ gⱼ gᵢ = 0`,
* `hsq2`— `gᵢ² = 0`,
* `hcyc`— `gᵢ g_{i+1} g_{i+2} = 0`

are enough.  The reason is the filtration `repW k` (the span of products of at least `k`
generators): `h4` gives `repW 4 = 0`, so the image of the free algebra lies in
`𝔽₂ ⊕ ⟨g₀,g₁,g₂⟩ ⊕ repW 2` (`Good`), and `gᵢ · (that) · gᵢ` is killed termwise by `hsq2`, `hsq`
and `repW 4 = 0`. -/

section Rep

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] (g : Fin 3 → A)

/-- Products of at least `k` of the `g i`. -/
def repProds (k : ℕ) : Set A := {a | ∃ l : List (Fin 3), k ≤ l.length ∧ a = (l.map g).prod}

/-- The `𝔽₂`-span of the products of at least `k` of the `g i`. -/
noncomputable def repW (k : ℕ) : Submodule (ZMod 2) A := Submodule.span (ZMod 2) (repProds g k)

variable {g}

omit [Algebra (ZMod 2) A] in
theorem repProds_anti {j k : ℕ} (h : j ≤ k) : repProds g k ⊆ repProds g j := by
  rintro a ⟨l, hl, rfl⟩; exact ⟨l, h.trans hl, rfl⟩

theorem repW_anti {j k : ℕ} (h : j ≤ k) : repW g k ≤ repW g j :=
  Submodule.span_mono (repProds_anti h)

omit [Algebra (ZMod 2) A] in
theorem repProds_mul (j k : ℕ) : repProds g j * repProds g k ⊆ repProds g (j + k) := by
  rw [Set.mul_subset_iff]
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [List.map_append, List.prod_append]

theorem repW_mul (j k : ℕ) : repW g j * repW g k ≤ repW g (j + k) := by
  rw [repW, repW, Submodule.span_mul_span]
  exact Submodule.span_mono (repProds_mul j k)

theorem g_mem_repW_one (i : Fin 3) : g i ∈ repW g 1 :=
  Submodule.subset_span ⟨[i], le_rfl, by simp⟩

theorem repW_four_eq_bot (h4 : ∀ a b c d : Fin 3, g a * g b * g c * g d = 0) :
    repW g 4 = ⊥ := by
  rw [repW, Submodule.span_eq_bot]
  rintro _ ⟨l, hl, rfl⟩
  match l, hl with
  | a :: b :: c :: d :: rest, _ =>
    have hsplit : ((a :: b :: c :: d :: rest).map g).prod
        = (g a * g b * g c * g d) * ((rest.map g)).prod := by simp [mul_assoc]
    rw [hsplit, h4, zero_mul]

/-- `repW 1` splits as (generators) + (products of length `≥ 2`). -/
theorem repW_one_le : repW g 1 ≤ Submodule.span (ZMod 2) (Set.range g) ⊔ repW g 2 := by
  rw [repW, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  match l, hl with
  | [j], _ => exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by simp⟩)
  | j :: k :: rest, _ =>
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j :: k :: rest, by simp, rfl⟩)

/-- The image of the free algebra sits in `𝔽₂ · 1 ⊕ repW 1`. -/
def Good (m : A) : Prop := ∃ α : ZMod 2, m - algebraMap (ZMod 2) A α ∈ repW g 1

theorem Good_algebraMap (α : ZMod 2) : Good (g := g) (algebraMap (ZMod 2) A α) :=
  ⟨α, by rw [sub_self]; exact Submodule.zero_mem _⟩

theorem Good_g (i : Fin 3) : Good (g := g) (g i) :=
  ⟨0, by rw [map_zero, sub_zero]; exact g_mem_repW_one i⟩

theorem Good_add {m m' : A} (h : Good (g := g) m) (h' : Good (g := g) m') :
    Good (g := g) (m + m') := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨α', hα'⟩ := h'
  refine ⟨α + α', ?_⟩
  have : m + m' - algebraMap (ZMod 2) A (α + α')
      = (m - algebraMap (ZMod 2) A α) + (m' - algebraMap (ZMod 2) A α') := by
    rw [map_add]; abel
  rw [this]
  exact Submodule.add_mem _ hα hα'

theorem Good_mul {m m' : A} (h : Good (g := g) m) (h' : Good (g := g) m') :
    Good (g := g) (m * m') := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨α', hα'⟩ := h'
  refine ⟨α * α', ?_⟩
  set u := m - algebraMap (ZMod 2) A α with hu
  set u' := m' - algebraMap (ZMod 2) A α' with hu'
  have hid : m * m' - algebraMap (ZMod 2) A (α * α')
      = algebraMap (ZMod 2) A α * u' + u * algebraMap (ZMod 2) A α' + u * u' := by
    rw [hu, hu', map_mul]; noncomm_ring
  rw [hid]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hα'
  · rw [← Algebra.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hα
  · exact repW_anti (by norm_num) (repW_mul 1 1 (Submodule.mul_mem_mul hα hα'))

theorem Good_of_free (s : R_24Free) : Good (g := g) (FreeAlgebra.lift (ZMod 2) g s) := by
  induction s using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Good_algebraMap r
  | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact Good_g i
  | add p q hp hq => rw [map_add]; exact Good_add hp hq
  | mul p q hp hq => rw [map_mul]; exact Good_mul hp hq

/-- `gᵢ · repW 1 · gᵢ = 0`: length-one words die by `hsq`, longer ones by `repW 4 = 0`. -/
theorem gen_mul_repW_one_mul_gen (h4 : ∀ a b c d : Fin 3, g a * g b * g c * g d = 0)
    (hsq : ∀ i j : Fin 3, g i * g j * g i = 0) (i : Fin 3) {u : A} (hu : u ∈ repW g 1) :
    g i * u * g i = 0 := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (repW_one_le hu)
  have h1 : g i * v * g i = 0 := by
    refine Submodule.span_induction (p := fun v _ => g i * v * g i = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩; exact hsq i j
    · simp
    · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb, add_zero]
    · intro c a _ ha; rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]
  have h2 : g i * w * g i = 0 := by
    have hmem : g i * w * g i ∈ repW g 4 :=
      repW_mul 3 1 (Submodule.mul_mem_mul
        (repW_mul 1 2 (Submodule.mul_mem_mul (g_mem_repW_one i) hw)) (g_mem_repW_one i))
    rwa [repW_four_eq_bot h4, Submodule.mem_bot] at hmem
  rw [mul_add, add_mul, h1, h2, add_zero]

/-- **Lifting a triple to a representation of `R_24`.** -/
theorem exists_lift (h4 : ∀ a b c d : Fin 3, g a * g b * g c * g d = 0)
    (hsq : ∀ i j : Fin 3, g i * g j * g i = 0) (hsq2 : ∀ i : Fin 3, g i * g i = 0)
    (hcyc : ∀ i : Fin 3, g i * g (i + 1) * g (i + 2) = 0) :
    ∃ ψ : R_24 →ₐ[ZMod 2] A, ∀ i, ψ (gen i) = g i := by
  have key : ∀ (i : Fin 3) (s : R_24Free),
      g i * (FreeAlgebra.lift (ZMod 2) g s) * g i = 0 := by
    intro i s
    obtain ⟨α, hα⟩ := Good_of_free (g := g) s
    set m := (FreeAlgebra.lift (ZMod 2) g) s with hm
    have hsplit : m = algebraMap (ZMod 2) A α + (m - algebraMap (ZMod 2) A α) := by abel
    have hA : g i * algebraMap (ZMod 2) A α * g i = 0 := by
      rw [← Algebra.commutes, mul_assoc, hsq2 i, mul_zero]
    rw [hsplit, mul_add, add_mul, hA, gen_mul_repW_one_mul_gen h4 hsq i hα, add_zero]
  have hg : ∀ i : Fin 3, (FreeAlgebra.lift (ZMod 2) g) (R_24.g i) = g i := by
    intro i
    rw [show R_24.g i = FreeAlgebra.ι (ZMod 2) i from rfl, FreeAlgebra.lift_ι_apply]
  refine ⟨RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) g, ?_⟩, ?_⟩
  · rintro _ _ (⟨i, s⟩ | ⟨i⟩)
    · rw [map_mul, map_mul, map_zero, hg]
      exact key i s
    · rw [map_mul, map_mul, map_zero, hg, hg, hg]
      exact hcyc i
  · intro i
    rw [gen, mk, RingQuot.liftAlgHom_mkAlgHom_apply, hg]

end Rep

end R_24

end DartLean
