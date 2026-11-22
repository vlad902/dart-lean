module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_103.Localizations

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000103` is a Bézout ring (`PROP_000067`)

An element `f` of `R = ℚ[M]` is determined by its "lines"
`Ψ_d f ∈ ℚ[X]` (`d ∈ ℚ`, `R_103.Reduced.exists_Psi_ne_zero`), and near a level `c` it agrees with
its line model `σ_c (Ψ_c f)` (`Psi_eq_Psi_sig`: on every line `d` that is not separated from `c`
by a level of the support of `f`).  For `f, g` we build `h, a, b, u, v` with `f = u h`,
`g = v h`, `h = a f + b g` region by region:

* **one level** (`good_of_line`): near `c`, take the Euclidean gcd `D` of `Ψ_c f`, `Ψ_c g` in
  `ℚ[X]` with its Bézout coefficients, all pushed back by `σ_c`;
* **gluing at a non-level `z`** (`good_glue`): rescale the right-hand data by a scalar so that
  the two `h`'s agree on line `z` (they are nonzero constants there, or both zero), and combine
  `w = w₁ T_z + w₂ (1 − T_z)`; on line `z` this linearly interpolates the coefficients.

Strong induction on the number of levels below a cut (`good_Iic`) and one last gluing give the
data on all lines, hence `(f, g) = (h)`. -/

namespace R_103

open R_103.Reduced R_103

theorem ext_Psi {f g : MonoidAlgebra ℚ M_103} (h : ∀ d, Psi d f = Psi d g) : f = g := by
  by_contra hne
  obtain ⟨w, hw⟩ := exists_Psi_ne_zero (sub_ne_zero.mpr hne)
  exact hw (by rw [map_sub, h w, sub_self])

theorem Psi_t_of_gt {d z : ℚ} (h : d < z) : Psi d (t z) = 1 := by
  rw [t, Psi_E, wt_gt (show d < (⟨z, 1⟩ : L_103).val from h)]

theorem Psi_t_of_lt {d z : ℚ} (h : z < d) : Psi d (t z) = 0 := by
  rw [t, Psi_E, wt_lt (show (⟨z, 1⟩ : L_103).val < d from h)]

/-- **Local model.**  On a line `d` not separated from `c` by a level of `f`, `f` agrees with
`σ_c (Ψ_c f)`. -/
theorem Psi_eq_Psi_sig (f : MonoidAlgebra ℚ M_103) (c d : ℚ)
    (hsep : ∀ p : L_103, (p : M_103) ∈ f.coeff.support → p.val ≠ c →
      (p.val < c → p.val < d) ∧ (c < p.val → d < p.val)) :
    Psi d f = Psi d (sig c (Psi c f)) := by
  set K : MonoidAlgebra ℚ M_103 →ₐ[ℚ] ℚ[X] := (Psi d).comp ((sig c).comp (Psi c)) with hK
  change Psi d f = K f
  rw [MonoidAlgebra.lift_unique (Psi d) f, MonoidAlgebra.lift_unique K f]
  refine Finsupp.sum_congr fun g hg => ?_
  congr 1
  rcases eq_one_or_coe g with rfl | ⟨p, rfl⟩
  · rw [← MonoidAlgebra.one_def, map_one, map_one]
  · have hE : MonoidAlgebra.single (p : M_103) (1 : ℚ) = E p := rfl
    rw [hE, hK, AlgHom.comp_apply, AlgHom.comp_apply, Psi_E c p]
    rcases lt_trichotomy p.val c with hlt | heq | hgt
    · rw [wt_lt hlt, map_zero, map_zero, Psi_E, wt_lt ((hsep p hg hlt.ne).1 hlt)]
    · rw [wt_eq heq, map_pow, sig, aeval_X, t_pow]
      congr 2
      exact L_103.ext' heq rfl
    · rw [wt_gt hgt, map_one, map_one, Psi_E, wt_gt ((hsep p hg hgt.ne').2 hgt)]

/-- Off the levels of `f`, the line `Ψ_z f` is a constant. -/
theorem Psi_eq_C (f : MonoidAlgebra ℚ M_103) (z : ℚ)
    (hz : ∀ p : L_103, (p : M_103) ∈ f.coeff.support → p.val ≠ z) :
    Psi z f = C ((Psi z f).coeff 0) := by
  ext k
  rw [coeff_C]
  split_ifs with hk
  · subst hk; rfl
  · rw [coeff_Psi]
    refine Finset.sum_eq_zero fun g hg => ?_
    rcases eq_one_or_coe g with rfl | ⟨p, rfl⟩
    · simp [coeff_one, hk]
    · rw [Phi_coe]
      rcases lt_or_gt_of_ne (hz p hg) with h | h
      · rw [wt_lt h]; simp
      · rw [wt_gt h]; simp [coeff_one, hk]

/-- Bézout data for `f, g` valid on the lines in `I`. -/
def Good (f g : MonoidAlgebra ℚ M_103) (I : Set ℚ) : Prop :=
  ∃ h a b u v : MonoidAlgebra ℚ M_103, ∀ d ∈ I, Psi d f = Psi d (u * h) ∧
    Psi d g = Psi d (v * h) ∧ Psi d h = Psi d (a * f + b * g)

theorem Good.mono {f g : MonoidAlgebra ℚ M_103} {I J : Set ℚ} (hJI : J ⊆ I) (h : Good f g I) :
    Good f g J := by
  obtain ⟨h, a, b, u, v, H⟩ := h
  exact ⟨h, a, b, u, v, fun d hd => H d (hJI hd)⟩

/-- **One level**: Euclidean gcd on the line `c`, pushed back by `σ_c`. -/
theorem good_of_line (f g : MonoidAlgebra ℚ M_103) (c : ℚ) (I : Set ℚ)
    (hf : ∀ d ∈ I, Psi d f = Psi d (sig c (Psi c f)))
    (hg : ∀ d ∈ I, Psi d g = Psi d (sig c (Psi c g))) : Good f g I := by
  set P := Psi c f with hP
  set Q := Psi c g with hQ
  set D := EuclideanDomain.gcd P Q with hD
  obtain ⟨U, hU⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨V, hV⟩ := EuclideanDomain.gcd_dvd_right P Q
  have key : D = EuclideanDomain.gcdA P Q * P + EuclideanDomain.gcdB P Q * Q := by
    rw [hD, EuclideanDomain.gcd_eq_gcd_ab]; ring
  refine ⟨sig c D, sig c (EuclideanDomain.gcdA P Q), sig c (EuclideanDomain.gcdB P Q),
    sig c U, sig c V, fun d hd => ⟨?_, ?_, ?_⟩⟩
  · rw [hf d hd, ← map_mul (sig c)]
    congr 2
    rw [← hD] at hU
    rw [hU]; ring
  · rw [hg d hd, ← map_mul (sig c)]
    congr 2
    rw [← hD] at hV
    rw [hV]; ring
  · simp only [map_add, map_mul]
    rw [hf d hd, hg d hd, key]
    simp only [map_add, map_mul]

/-- **Gluing at a non-level `z`.** -/
theorem good_glue {f g : MonoidAlgebra ℚ M_103} {I J : Set ℚ} {z : ℚ}
    (hI : I ⊆ Set.Iic z) (hJ : J ⊆ Set.Ici z) (hzI : z ∈ I) (hzJ : z ∈ J) {α β : ℚ}
    (hα : Psi z f = C α) (hβ : Psi z g = C β) (h1 : Good f g I) (h2 : Good f g J) :
    Good f g (I ∪ J) := by
  obtain ⟨h₁, a₁, b₁, u₁, v₁, H1⟩ := h1
  obtain ⟨h₂, a₂, b₂, u₂, v₂, H2⟩ := h2
  obtain ⟨e1f, e1g, e1h⟩ := H1 z hzI
  obtain ⟨e2f, e2g, e2h⟩ := H2 z hzJ
  rw [map_mul, hα] at e1f e2f
  rw [map_mul, hβ] at e1g e2g
  rw [map_add, map_mul, map_mul, hα, hβ] at e1h e2h
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℚ, s ≠ 0 ∧ Psi z h₁ = C s * Psi z h₂ := by
    by_cases hαβ : α = 0 ∧ β = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [e1h, e2h, hαβ.1, hαβ.2]; simp
    · have hu : ∀ H U V : ℚ[X], C α = U * H → C β = V * H → IsUnit H := by
        intro H U V hU hV
        rcases not_and_or.mp hαβ with h | h
        · exact isUnit_of_mul_isUnit_right (hU ▸ isUnit_C.mpr (Ne.isUnit h))
        · exact isUnit_of_mul_isUnit_right (hV ▸ isUnit_C.mpr (Ne.isUnit h))
      obtain ⟨κ₁, hκ₁, e1⟩ := Polynomial.isUnit_iff.mp (hu _ _ _ e1f e1g)
      obtain ⟨κ₂, hκ₂, e2⟩ := Polynomial.isUnit_iff.mp (hu _ _ _ e2f e2g)
      refine ⟨κ₁ / κ₂, div_ne_zero hκ₁.ne_zero hκ₂.ne_zero, ?_⟩
      rw [← e1, ← e2, ← C_mul, div_mul_cancel₀ _ hκ₂.ne_zero]
  have hss : C s⁻¹ * C s = 1 := by rw [← C_mul, inv_mul_cancel₀ hs0, C_1]
  set S := algebraMap ℚ (MonoidAlgebra ℚ M_103) s
  set Si := algebraMap ℚ (MonoidAlgebra ℚ M_103) s⁻¹
  refine ⟨h₁ * t z + S * h₂ * (1 - t z), a₁ * t z + S * a₂ * (1 - t z),
    b₁ * t z + S * b₂ * (1 - t z), u₁ * t z + Si * u₂ * (1 - t z),
    v₁ * t z + Si * v₂ * (1 - t z), fun d hd => ?_⟩
  have hS : Psi d S = C s := by rw [AlgHom.commutes, Polynomial.algebraMap_eq]
  have hSi : Psi d Si = C s⁻¹ := by rw [AlgHom.commutes, Polynomial.algebraMap_eq]
  rcases lt_trichotomy d z with hlt | rfl | hgt
  · have hdI : d ∈ I := hd.resolve_right fun h => absurd (hJ h) (not_le.mpr hlt)
    obtain ⟨f1, g1, k1⟩ := H1 d hdI
    simp only [map_add, map_mul, map_sub, map_one, Psi_t_of_gt hlt] at f1 g1 k1 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [f1]; ring
    · rw [g1]; ring
    · rw [k1]; ring
  · simp only [map_add, map_mul, map_sub, map_one, Psi_t_self, hα, hβ, hS, hSi]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination X * e1f + (1 - X) * e2f -
        (1 - X) * Psi d u₂ * Psi d h₂ * hss +
        ((Psi d u₁ * X + C s⁻¹ * Psi d u₂ * (1 - X)) * (1 - X) -
          (1 - X) * C s⁻¹ * Psi d u₂) * hs
    · linear_combination X * e1g + (1 - X) * e2g -
        (1 - X) * Psi d v₂ * Psi d h₂ * hss +
        ((Psi d v₁ * X + C s⁻¹ * Psi d v₂ * (1 - X)) * (1 - X) -
          (1 - X) * C s⁻¹ * Psi d v₂) * hs
    · linear_combination X * e1h + C s * (1 - X) * e2h
  · have hdJ : d ∈ J := hd.resolve_left fun h => absurd (hI h) (not_le.mpr hgt)
    obtain ⟨f2, g2, k2⟩ := H2 d hdJ
    simp only [map_add, map_mul, map_sub, map_one, Psi_t_of_lt hgt, hS, hSi] at f2 g2 k2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination f2 - Psi d u₂ * Psi d h₂ * hss
    · linear_combination g2 - Psi d v₂ * Psi d h₂ * hss
    · linear_combination C s * k2

/-- The data on all lines gives `(f, g) = (h)`. -/
theorem isPrincipal_of_good {f g : MonoidAlgebra ℚ M_103} (hG : Good f g Set.univ) :
    (Ideal.span {f, g}).IsPrincipal := by
  obtain ⟨h, a, b, u, v, H⟩ := hG
  have hf : f = u * h := ext_Psi fun d => (H d trivial).1
  have hg : g = v * h := ext_Psi fun d => (H d trivial).2.1
  have hh : h = a * f + b * g := ext_Psi fun d => (H d trivial).2.2
  refine ⟨⟨h, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton'.mpr ⟨u, hf.symm⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨v, hg.symm⟩
  · rw [Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hh]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- **Induction over the levels below a cut `w`.** -/
theorem good_Iic (f g : MonoidAlgebra ℚ M_103) (F : Finset ℚ)
    (hF : ∀ p : L_103, ((p : M_103) ∈ f.coeff.support ∨ (p : M_103) ∈ g.coeff.support) →
      p.val ∈ F) :
    ∀ n : ℕ, ∀ w : ℚ, w ∉ F → (F.filter (· < w)).card = n → Good f g (Set.Iic w) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hcard
  have hne : ∀ p : L_103, ((p : M_103) ∈ f.coeff.support ∨ (p : M_103) ∈ g.coeff.support) →
      p.val ≠ w := fun p hp h => hw (h ▸ hF p hp)
  rcases (F.filter (· < w)).eq_empty_or_nonempty with hE | hNE
  · -- no level below `w`: one line at `c = w`
    have hsep : ∀ p : L_103, ((p : M_103) ∈ f.coeff.support ∨ (p : M_103) ∈ g.coeff.support) →
        p.val ≠ w → ∀ d ∈ Set.Iic w, (p.val < w → p.val < d) ∧ (w < p.val → d < p.val) := by
      intro p hp _ d hd
      have hgt : ¬ p.val < w := fun h => by
        have : p.val ∈ F.filter (· < w) := Finset.mem_filter.mpr ⟨hF p hp, h⟩
        rw [hE] at this; exact Finset.notMem_empty _ this
      exact ⟨fun h => absurd h hgt, fun h => lt_of_le_of_lt hd h⟩
    exact good_of_line f g w _
      (fun d hd => Psi_eq_Psi_sig f w d fun p hp hpc => hsep p (Or.inl hp) hpc d hd)
      (fun d hd => Psi_eq_Psi_sig g w d fun p hp hpc => hsep p (Or.inr hp) hpc d hd)
  · set c := (F.filter (· < w)).max' hNE with hc
    have hcmem := Finset.mem_filter.mp ((F.filter (· < w)).max'_mem hNE)
    have hcw : c < w := hcmem.2
    set G := F.filter (· < c) with hG
    obtain ⟨z, hzc, hzG⟩ : ∃ z : ℚ, z < c ∧ ∀ v ∈ F, v < c → v < z := by
      rcases G.eq_empty_or_nonempty with hGE | hGN
      · refine ⟨c - 1, by linarith, fun v hv hvc => ?_⟩
        have : v ∈ G := Finset.mem_filter.mpr ⟨hv, hvc⟩
        rw [hGE] at this; exact absurd this (Finset.notMem_empty _)
      · have hmc : G.max' hGN < c := (Finset.mem_filter.mp (G.max'_mem hGN)).2
        refine ⟨(G.max' hGN + c) / 2, by linarith, fun v hv hvc => ?_⟩
        have : v ≤ G.max' hGN := G.le_max' v (Finset.mem_filter.mpr ⟨hv, hvc⟩)
        linarith
    have hzF : z ∉ F := fun h => lt_irrefl z (hzG z h hzc)
    have hlt : (F.filter (· < z)).card < n := by
      rw [← hcard]
      refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
      · obtain ⟨hvF, hvz⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hvF, by linarith⟩
      · have := (Finset.mem_filter.mp (hsub ((F.filter (· < w)).max'_mem hNE))).2
        rw [← hc] at this; linarith
    have hleft : Good f g (Set.Iic z) := ih _ hlt z hzF rfl
    have hsep : ∀ p : L_103, ((p : M_103) ∈ f.coeff.support ∨ (p : M_103) ∈ g.coeff.support) →
        p.val ≠ c → ∀ d ∈ Set.Icc z w, (p.val < c → p.val < d) ∧ (c < p.val → d < p.val) := by
      intro p hp _ d hd
      refine ⟨fun h => lt_of_lt_of_le (hzG _ (hF p hp) h) hd.1, fun h => ?_⟩
      have hpw : ¬ p.val < w := fun h' => by
        have : p.val ≤ c := (F.filter (· < w)).le_max' _ (Finset.mem_filter.mpr ⟨hF p hp, h'⟩)
        linarith
      exact lt_of_le_of_lt hd.2 (lt_of_le_of_ne (not_lt.mp hpw) (hne p hp).symm)
    have hright : Good f g (Set.Icc z w) := good_of_line f g c _
      (fun d hd => Psi_eq_Psi_sig f c d fun p hp hpc => hsep p (Or.inl hp) hpc d hd)
      (fun d hd => Psi_eq_Psi_sig g c d fun p hp hpc => hsep p (Or.inr hp) hpc d hd)
    have hzf : ∀ p : L_103, (p : M_103) ∈ f.coeff.support → p.val ≠ z :=
      fun p hp h => hzF (h ▸ hF p (Or.inl hp))
    have hzg : ∀ p : L_103, (p : M_103) ∈ g.coeff.support → p.val ≠ z :=
      fun p hp h => hzF (h ▸ hF p (Or.inr hp))
    have hglue := good_glue (I := Set.Iic z) (J := Set.Icc z w) (z := z) subset_rfl
      (fun d hd => hd.1) (Set.mem_Iic.mpr le_rfl) ⟨le_rfl, by linarith⟩ (Psi_eq_C f z hzf) (Psi_eq_C g z hzg)
      hleft hright
    refine hglue.mono fun d hd => ?_
    rcases le_or_gt d z with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.le, hd⟩

theorem isPrincipal_pair (f g : MonoidAlgebra ℚ M_103) : (Ideal.span {f, g}).IsPrincipal := by
  classical
  set F : Finset ℚ := ((f.coeff.support ∪ g.coeff.support).preimage (fun p : L_103 => (p : M_103))
    (Function.Injective.injOn WithOne.coe_injective)).image L_103.val with hFdef
  have hF : ∀ p : L_103, ((p : M_103) ∈ f.coeff.support ∨ (p : M_103) ∈ g.coeff.support) →
      p.val ∈ F := fun p hp =>
    Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr (Finset.mem_union.mpr hp))
  set w := (insert 0 F).max' (Finset.insert_nonempty _ _) + 1 with hw
  have hFw : ∀ v ∈ F, v < w := fun v hv => by
    have := (insert 0 F).le_max' v (Finset.mem_insert_of_mem hv); linarith
  have hwF : w ∉ F := fun h => lt_irrefl w (hFw w h)
  have hleft : Good f g (Set.Iic w) := good_Iic f g F hF _ w hwF rfl
  have hsep : ∀ p : L_103, ((p : M_103) ∈ f.coeff.support ∨ (p : M_103) ∈ g.coeff.support) →
      p.val ≠ w → ∀ d ∈ Set.Ici w, (p.val < w → p.val < d) ∧ (w < p.val → d < p.val) := by
    intro p hp _ d hd
    exact ⟨fun h => lt_of_lt_of_le h hd, fun h => absurd (hFw _ (hF p hp)) (not_lt.mpr h.le)⟩
  have hright : Good f g (Set.Ici w) := good_of_line f g w _
    (fun d hd => Psi_eq_Psi_sig f w d fun p hp hpc => hsep p (Or.inl hp) hpc d hd)
    (fun d hd => Psi_eq_Psi_sig g w d fun p hp hpc => hsep p (Or.inr hp) hpc d hd)
  have hwf : ∀ p : L_103, (p : M_103) ∈ f.coeff.support → p.val ≠ w :=
    fun p hp h => hwF (h ▸ hF p (Or.inl hp))
  have hwg : ∀ p : L_103, (p : M_103) ∈ g.coeff.support → p.val ≠ w :=
    fun p hp h => hwF (h ▸ hF p (Or.inr hp))
  have hglue := good_glue (I := Set.Iic w) (J := Set.Ici w) subset_rfl subset_rfl
    (Set.mem_Iic.mpr le_rfl) (Set.mem_Ici.mpr le_rfl) (Psi_eq_C f w hwf) (Psi_eq_C g w hwg)
    hleft hright
  exact isPrincipal_of_good (hglue.mono fun d _ => le_total d w)

end R_103

/-- **`RING_000103` is a (left) Bézout ring** (`PROP_000067`). -/
@[dart_ring_property]
theorem P_67_left_R_103 : P_67.left R_103 := by
  change IsBezout (MonoidAlgebra ℚ M_103)
  exact IsBezout.iff_span_pair_isPrincipal.mpr R_103.isPrincipal_pair

end DartLean
