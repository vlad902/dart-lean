module

public import DartLean.Slop.Localization.LocalizationBooleanFin
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingTheorems.T_344
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! # `P(ℕ × ℕ)/fin` is not FPF, while `∏ 𝔽₂` is

`B = ∏_{ℕ × ℕ} 𝔽₂` is commutative and self-injective, hence FPF (`T_344`, Faith).  Its
localization `T = B[S⁻¹] ≅ P(ℕ × ℕ)/fin` (`LocalizationBooleanFin.lean`) is **not** FPF, by an
explicit two-generated faithful module that is not a generator:

* `J₁ = (cₙ)ₙ` (the column indicators) and `J₂ = (t_g)_g` (the transversal indicators) satisfy
  `J₁ J₂ = 0`, so in the Boolean ring `T` also `J₁ ∩ J₂ = 0`, and `M = T/J₁ × T/J₂` is faithful.
* Every map `T/J → T` has image in `ann J`, so every map `Mⁿ → T` has image in
  `ann J₁ + ann J₂`.  That ideal is proper: if `1 = u + v`, `u = [b]` kills every column, so every
  column of `b` is almost `0`; a transversal `t_g` through zeros of `b` lies in `J₂`, so
  `0 = v t_g = (1 - u) t_g`, yet `(1 - b) · 1_{(n, g n)} = 1_{(n, g n)}` has infinite support.

This is the concrete content of Faith–Page, *FPF Ring Theory*, LMS LNS 88 (1984), Thm. 3.9A
(a commutative von Neumann regular ring is FPF iff self-injective) for this pair. -/

universe u

namespace DartLean

namespace LocBoolFin

/-- The column ideal `J₁`. -/
def J1 : Ideal T.{u} := Ideal.span (Set.range fun n => algebraMap B T (col n))

/-- The transversal ideal `J₂`. -/
def J2 : Ideal T.{u} := Ideal.span (Set.range fun g : ℕ → ℕ => algebraMap B T (tr g))

theorem T_idem (t : T.{u}) : t * t = t := by
  obtain ⟨b, rfl⟩ := algebraMap_surjective t
  rw [← map_mul, B_idem]

theorem J1_mul_J2 : J1.{u} * J2 = ⊥ := by
  rw [J1, J2, Ideal.span_mul_span, eq_bot_iff, Ideal.span_le]
  rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  change _ ∈ (⊥ : Ideal T)
  dsimp only
  rw [Ideal.mem_bot, ← map_mul, algebraMap_eq_zero_iff]
  exact supp_col_mul_tr_finite n g

theorem eq_zero_of_mem_J1_J2 {r : T.{u}} (h1 : r ∈ J1) (h2 : r ∈ J2) : r = 0 := by
  have : r * r ∈ J1 * J2 := Ideal.mul_mem_mul h1 h2
  rw [J1_mul_J2, Ideal.mem_bot, T_idem] at this
  exact this

theorem smul_mk_one (J : Ideal T.{u}) (r : T) :
    r • Ideal.Quotient.mk J (1 : T) = Ideal.Quotient.mk J r := by
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rfl

/-- The module `M = T/J₁ × T/J₂`. -/
abbrev MM : Type u := (T.{u} ⧸ J1.{u}) × (T.{u} ⧸ J2.{u})

theorem faithful_MM : FaithfulSMul T.{u} MM.{u} := by
  refine ⟨fun {r₁ r₂} h => ?_⟩
  rw [← sub_eq_zero]
  have hmem : ∀ (J : Ideal T.{u}) (r : T), r • (Ideal.Quotient.mk J 1) = 0 → r ∈ J := by
    intro J r hr
    rwa [smul_mk_one, Ideal.Quotient.eq_zero_iff_mem] at hr
  refine eq_zero_of_mem_J1_J2 (hmem _ _ ?_) (hmem _ _ ?_)
  · have := congrArg Prod.fst (h (Ideal.Quotient.mk J1 1, 0))
    simp only [Prod.smul_fst] at this
    rw [sub_smul, this, sub_self]
  · have := congrArg Prod.snd (h (0, Ideal.Quotient.mk J2 1))
    simp only [Prod.smul_snd] at this
    rw [sub_smul, this, sub_self]

/-- Every map `T/J → T` lands in `ann J`. -/
theorem mem_annihilator_of_quot (J : Ideal T.{u}) (φ : (T ⧸ J) →ₗ[T] T) (x : T ⧸ J) :
    φ x ∈ J.annihilator := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Submodule.mem_annihilator]
  intro j hj
  have hc : j * φ (Ideal.Quotient.mk J 1) = 0 := by
    rw [← smul_eq_mul, ← map_smul, smul_mk_one, Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]
  rw [← smul_mk_one, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_comm _ j, hc, mul_zero]

theorem one_notMem_sup : (1 : T.{u}) ∉ J1.annihilator ⊔ J2.annihilator := by
  intro h
  obtain ⟨u', hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
  obtain ⟨b, rfl⟩ := algebraMap_surjective u'
  rw [Submodule.mem_annihilator] at hu hv
  have hcol : ∀ n, {m | b.down (n, m) ≠ 0}.Finite := by
    intro n
    have h0 := hu _ (Ideal.subset_span ⟨n, rfl⟩)
    rw [smul_eq_mul, ← map_mul, algebraMap_eq_zero_iff] at h0
    refine (col_finite n h0).subset fun m hm => ?_
    simpa [col] using hm
  choose g hg using fun n => exists_ne_of_finite (p := fun m => b.down (n, m) = 0) (by
    simpa using hcol n)
  have h0 := hv _ (Ideal.subset_span ⟨g, rfl⟩)
  rw [smul_eq_mul, ← sub_eq_of_eq_add' huv.symm, sub_mul, one_mul, ← map_mul, sub_eq_zero,
    algebraMap_eq_iff] at h0
  refine infinite_of_transversal g (fun n => ?_) h0
  simp [hg n, tr_down_self]

/-- Generic form of `mem_annihilator_of_quot` over any commutative ring (instance search over
an abstract ring is much cheaper than over the localization `T`). -/
private theorem mem_annihilator_of_quot' {R : Type*} [CommRing R] (J : Ideal R)
    (φ : (R ⧸ J) →ₗ[R] R) (x : R ⧸ J) : φ x ∈ J.annihilator := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmk : ∀ r : R, r • Ideal.Quotient.mk J (1 : R) = Ideal.Quotient.mk J r := fun r => by
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rfl
  rw [Submodule.mem_annihilator]
  intro j hj
  have hc : j * φ (Ideal.Quotient.mk J 1) = 0 := by
    rw [← smul_eq_mul, ← map_smul, hmk, Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]
  rw [← hmk, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_comm _ j, hc, mul_zero]

/-- Every map `(R/I × R/J)ⁿ → R` lands in `ann I + ann J`. -/
private theorem map_mem_sup_annihilator {R : Type*} [CommRing R] (I J : Ideal R) (n : ℕ)
    (f : (Fin n → (R ⧸ I) × (R ⧸ J)) →ₗ[R] R) (v : Fin n → (R ⧸ I) × (R ⧸ J)) :
    f v ∈ I.annihilator ⊔ J.annihilator := by
  rw [← Finset.univ_sum_single v, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hvi : Pi.single i (v i) =
      Pi.single (M := fun _ : Fin n => (R ⧸ I) × (R ⧸ J)) i ((v i).1, 0) +
        Pi.single (M := fun _ : Fin n => (R ⧸ I) × (R ⧸ J)) i (0, (v i).2) := by
    rw [← Pi.single_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hvi, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · exact mem_annihilator_of_quot' I
      (f ∘ₗ LinearMap.single R (fun _ => (R ⧸ I) × (R ⧸ J)) i ∘ₗ LinearMap.inl R _ _) (v i).1
  · exact mem_annihilator_of_quot' J
      (f ∘ₗ LinearMap.single R (fun _ => (R ⧸ I) × (R ⧸ J)) i ∘ₗ LinearMap.inr R _ _) (v i).2

private theorem finite_quot_prod {R : Type*} [CommRing R] (I J : Ideal R) :
    Module.Finite R ((R ⧸ I) × (R ⧸ J)) := inferInstance

/-- **`T = P(ℕ × ℕ)/fin` is not FPF.** -/
theorem not_P_79_T : ¬ P_79.left T.{u} := by
  intro h
  obtain ⟨n, f, hf⟩ := h MM (finite_quot_prod J1 J2) faithful_MM
  obtain ⟨v, hv⟩ := hf 1
  exact one_notMem_sup (hv ▸ map_mem_sup_annihilator J1 J2 n f v)

/-- `B = ∏ 𝔽₂` is FPF: commutative and self-injective (`T_344`). -/
theorem P_79_B : P_79.left B.{u} :=
  (T_344 ⟨CommMagma.to_isCommutative, P_80_B,
    RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_80_B⟩).2

end LocBoolFin

end DartLean
