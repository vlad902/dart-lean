module

public import DartLean.Slop.Rings.R_189.Properties
public import DartLean.Slop.Matrix.CornerCenterScalar

@[expose] public section

namespace DartLean

/-! # `RING_000189` is compressible (`PROP_000144`)

Let `g ∈ R_189` be idempotent and `c ∈ Z(gRg)`.  We show `c = λ g` for some `λ ∈ ℚ`, by looking
at the faithful representation `rep189` on the free `ℚ`-module on finite paths, which splits as
`⊕_z V_z` with `V_z` spanned by the paths ending at `z`.

* **Scalar on each `V_z`** (`exists_scalar`).  If `g V_z ≠ 0`, pick a path `x` ending at `z`
  with `g δ_x ≠ 0` and a path `y` of maximal length in the support of `g δ_x`; then
  `y* g δ_x = μ δ_z` with `μ ≠ 0`.  The corner `z (y* g c g p_x) δ_z = κ δ_z` (the only path from
  `z` to `z` is trivial: `E_{F(ℝ)}` is acyclic), and commuting `c` with the corner element
  `g p_w z y* g` gives `c δ_w = (κ/μ) g δ_w` for every path `w` ending at `z`.
* **The scalars agree** (`scalar_eq_of_edge`).  For a fresh edge `f : z → y` (one not occurring as a
  ghost edge in `g p_x` or `c p_x`), appending `f` intertwines the action of these two elements
  on `δ_z` and `δ_{(z,[f])}`, so `λ_z = λ_y`; strong downward directedness (`strongDD_189`)
  provides a common `y` for any two vertices.

This is Abrams–Bell–Rangaswamy's "prime + locally matricial" argument, run in the path
representation instead of through the matricial structure.
-/

namespace R_189

open CohnPath

/-- The basis vector of the path `x` in the path representation. -/
noncomputable abbrev δp (x : Vert189 × List Edge189) : PMod ℚ Vert189 Edge189 :=
  Finsupp.single x (1 : ℚ)

theorem cycle_nil {z : Vert189} {m : List Edge189} (hm : IsPath src189 rng189 z m)
    (he : endp rng189 z m = z) : m = [] := by
  have h := length_add_card_le hm
  rw [he] at h
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem rep_pth_single {u : Vert189} {m : List Edge189} (hm : IsPath src189 rng189 u m)
    (t : List Edge189) :
    rep189 (S189.pth u m) (δp (endp rng189 u m, t)) = δp (u, m ++ t) := by
  rw [ckHom_pth S189 rep189 rep189_pv rep189_pe, stdCK_pth_single hm, ite_eq_left rfl]

theorem rep_pv_self (z : Vert189) : rep189 (S189.pv z) (δp (z, [])) = δp (z, []) := by
  rw [rep189_pv, stdV_single, ite_eq_left rfl]

/-- Restricting a vector of `V_z` to paths with source `z` leaves a multiple of `δ_z`. -/
theorem exists_pv_mul (z : Vert189) (r : R_189) :
    ∃ κ : ℚ, rep189 (S189.pv z * r) (δp (z, [])) = κ • δp (z, []) := by
  set f := rep189 r (δp (z, [])) with hf
  have hsupp : ∀ y ∈ f.support, IsPath src189 rng189 y.1 y.2 ∧ endp rng189 y.1 y.2 = z :=
    fun y hy => support_apply_path S189 rep189 rep189_pv rep189_pe rep189_ps adjoin_gens_eq_top
      r (u := z) (m := []) trivial hy
  refine ⟨f (z, []), ?_⟩
  rw [map_mul, mul_apply_eq_comp, ← hf]
  conv_lhs => rw [← Finsupp.sum_single f]
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single (z, [])]
  · rw [rep189_pv, stdV_single, ite_eq_left rfl, Finsupp.smul_single_one]
  · rintro ⟨w, m⟩ hy hne
    rw [rep189_pv, stdV_single]
    split_ifs with hw
    · subst hw
      have h := hsupp _ hy
      exact absurd (by rw [cycle_nil (z := w) (m := m) h.1 h.2]) hne
    · rfl
  · intro hz
    rw [Finsupp.notMem_support_iff.1 hz, Finsupp.single_zero, map_zero]

/-- Appending a fresh edge intertwines the action on `δ_z` and `δ_{(z,[f])}`. -/
theorem apply_cons_eq (c' : Option (PairIdx src189 rng189) →₀ ℚ) {w : Vert189} {f : Edge189}
    (hbad : [f] ∉ ghostLists c') :
    (Finsupp.linearCombination ℚ
      (CKSys.basisFam (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189)) c')
        (δp (w, [f]))
      = Finsupp.lmapDomain ℚ ℚ (fun y : Vert189 × List Edge189 => (y.1, y.2 ++ [f]))
        ((Finsupp.linearCombination ℚ
          (CKSys.basisFam (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189))
            src189 rng189)) c') (δp (w, []))) := by
  classical
  set gm : (Vert189 × List Edge189) → (Vert189 × List Edge189) := fun y => (y.1, y.2 ++ [f])
    with hgdef
  have hterm : ∀ i ∈ c'.support,
      (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189).basisFam i
          (δp (w, [f]))
        = Finsupp.lmapDomain ℚ ℚ gm
            ((stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189).basisFam i
              (δp (w, []))) := by
    intro i hi
    cases i with
    | none =>
        rw [stdCK_basisFam_none_single, stdCK_basisFam_none_single]
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hgdef]
    | some x =>
        rw [stdCK_basisFam_some_single, stdCK_basisFam_some_single]
        by_cases hw : w = x.u
        · subst hw
          by_cases hk : x.k = []
          · rw [hk]
            simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hgdef]
          · have h1 : ¬ (x.k <+: ([] : List Edge189)) := fun h => hk (List.prefix_nil.1 h)
            have h2 : ¬ (x.k <+: [f]) := by
              intro h
              have hlen : ([f] : List Edge189).length ≤ x.k.length := by
                have h1 : 1 ≤ x.k.length :=
                  Nat.one_le_iff_ne_zero.2 fun h => hk (List.eq_nil_of_length_eq_zero h)
                simpa using h1
              exact hbad (h.sublist.eq_of_length_le hlen ▸ mem_ghostLists hi)
            rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
            simp
        · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
          simp
  have hlc : ∀ x : Vert189 × List Edge189,
      (Finsupp.linearCombination ℚ
        (CKSys.basisFam (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189))
          c') (δp x)
        = c'.sum fun i a => a •
          ((stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189).basisFam i
            (δp x)) := by
    intro x
    have h := Finsupp.apply_linearCombination ℚ (LinearMap.applyₗ (δp x))
      (CKSys.basisFam (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189)) c'
    rw [Finsupp.linearCombination_apply] at h
    exact h
  rw [hlc, hlc, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [map_smul, hterm i hi]


section Corner

variable {g c : R_189} (hg : IsIdempotentElem g) (hc : c ∈ cornerCenter g)
include hg hc

theorem c_mul_g' : c * g = c := CornerScalar.c_mul_g hg hc

/-- `c` acts on `V_z` as a scalar multiple of `g`. -/
theorem exists_scalar (z : Vert189) :
    ∃ lam : ℚ, ∀ u m, IsPath src189 rng189 u m → endp rng189 u m = z →
      rep189 c (δp (u, m)) = lam • rep189 g (δp (u, m)) := by
  classical
  have hcg := c_mul_g' hg hc
  by_cases hact : ∃ u₀ m₀, IsPath src189 rng189 u₀ m₀ ∧ endp rng189 u₀ m₀ = z ∧
      rep189 g (δp (u₀, m₀)) ≠ 0
  · obtain ⟨u₀, m₀, hm₀, hz₀, hne⟩ := hact
    set w := rep189 g (δp (u₀, m₀)) with hw
    have hsupp : ∀ y ∈ w.support, IsPath src189 rng189 y.1 y.2 ∧ endp rng189 y.1 y.2 = z := by
      intro y hy
      rw [← hz₀]
      exact support_apply_path S189 rep189 rep189_pv rep189_pe rep189_ps adjoin_gens_eq_top
        g hm₀ hy
    obtain ⟨y₁, hy₁, hmax⟩ := Finset.exists_max_image w.support (fun y => y.2.length)
      (Finsupp.support_nonempty_iff.2 hne)
    obtain ⟨v₁, n₁⟩ := y₁
    have hred : rep189 (S189.pths v₁ n₁) w = Finsupp.single (z, []) (w (v₁, n₁)) := by
      have h1 := hsupp _ hy₁
      rw [ckHom_pths S189 rep189 rep189_pv rep189_ps, ← h1.2]
      refine pths_apply_of_maximal h1.1 hy₁ ?_
      rintro ⟨y1, y2⟩ hy hy1 hpre
      have hlen : y2.length ≤ n₁.length := hmax _ hy
      have hn : n₁ = y2 := hpre.sublist.eq_of_length_le hlen
      subst hn; subst hy1; rfl
    set μ := w (v₁, n₁) with hμ
    have hμ0 : μ ≠ 0 := Finsupp.mem_support_iff.1 hy₁
    set b := S189.pths v₁ n₁
    set a := g * S189.pth u₀ m₀
    have ha : rep189 a (δp (z, [])) = w := by
      rw [map_mul, mul_apply_eq_comp, ← hz₀, rep_pth_single hm₀, List.append_nil]
    have hgw : rep189 g w = w := by
      rw [hw, ← mul_apply_eq_comp, ← map_mul, hg.eq]
    have hbga : rep189 (b * g * a) (δp (z, [])) = μ • δp (z, []) := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha, hgw, hred,
        Finsupp.smul_single_one]
    obtain ⟨κ, hκ⟩ := exists_pv_mul z (b * g * c * a)
    refine ⟨μ⁻¹ * κ, fun u m hm hz => ?_⟩
    set s := S189.pth u m
    have hs : rep189 s (δp (z, [])) = δp (u, m) := by
      rw [← hz, rep_pth_single hm, List.append_nil]
    set X := g * (s * S189.pv z * b) * g
    have hcomm : c * X = X * c := hc.2 X ⟨_, rfl⟩
    have h1 : rep189 (X * a) (δp (z, [])) = μ • rep189 g (δp (u, m)) := by
      have : X * a = g * s * S189.pv z * (b * g * a) := by simp only [X, mul_assoc]
      rw [this, map_mul, mul_apply_eq_comp, hbga, map_smul, map_mul, map_mul,
        mul_apply_eq_comp, mul_apply_eq_comp, rep_pv_self, hs]
    have h2 : rep189 (X * c * a) (δp (z, [])) = κ • rep189 g (δp (u, m)) := by
      have : X * c * a = g * s * (S189.pv z * (b * g * c * a)) := by simp only [X, mul_assoc]
      rw [this, map_mul, mul_apply_eq_comp, hκ, map_smul, map_mul, mul_apply_eq_comp, hs]
    have h3 : rep189 (c * X * a) (δp (z, [])) = μ • rep189 c (δp (u, m)) := by
      rw [mul_assoc, map_mul, mul_apply_eq_comp, h1, map_smul, ← mul_apply_eq_comp,
        ← map_mul, hcg]
    rw [hcomm, h2] at h3
    rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  · push Not at hact
    refine ⟨0, fun u m hm hz => ?_⟩
    rw [zero_smul, ← hcg, map_mul, mul_apply_eq_comp, hact u m hm hz, map_zero]

omit hg hc in
/-- The scalars of `c` on `V_z` and on `V_{r(f)}` agree, for an edge `f` out of `z` that is
fresh for `g p_x` and `c p_x`, where `x` is a path ending at `z` with `g δ_x ≠ 0`. -/
theorem scalar_eq_of_edge {z : Vert189} {u : Vert189} {m : List Edge189}
    (hm : IsPath src189 rng189 u m) (hz : endp rng189 u m = z)
    (hne : rep189 g (δp (u, m)) ≠ 0) {lam mu : ℚ}
    (hlam : ∀ u m, IsPath src189 rng189 u m → endp rng189 u m = z →
      rep189 c (δp (u, m)) = lam • rep189 g (δp (u, m)))
    {f : Edge189} (hf : src189 f = z)
    (hmu : ∀ u m, IsPath src189 rng189 u m → endp rng189 u m = rng189 f →
      rep189 c (δp (u, m)) = mu • rep189 g (δp (u, m)))
    {cg cc : Option (PairIdx src189 rng189) →₀ ℚ}
    (hcg : rep189 (g * S189.pth u m) = Finsupp.linearCombination ℚ
      (CKSys.basisFam (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189)) cg)
    (hcc : rep189 (c * S189.pth u m) = Finsupp.linearCombination ℚ
      (CKSys.basisFam (stdCK : CKSys (Module.End ℚ (PMod ℚ Vert189 Edge189)) src189 rng189)) cc)
    (hbg : [f] ∉ ghostLists cg) (hbc : [f] ∉ ghostLists cc) : lam = mu := by
  classical
  set J := Finsupp.lmapDomain ℚ ℚ (fun y : Vert189 × List Edge189 => (y.1, y.2 ++ [f]))
  have hJinj : Function.Injective J := by
    refine Finsupp.mapDomain_injective ?_
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (List.append_cancel_right h.2)
  have hpth : rep189 (S189.pth u m) (δp (z, [f])) = δp (u, m ++ [f]) := by
    rw [← hz, rep_pth_single hm]
  have hpth0 : rep189 (S189.pth u m) (δp (z, [])) = δp (u, m) := by
    rw [← hz, rep_pth_single hm, List.append_nil]
  have e1 : rep189 g (δp (u, m ++ [f])) = J (rep189 g (δp (u, m))) := by
    rw [← hpth, ← mul_apply_eq_comp, ← map_mul, hcg, apply_cons_eq cg hbg, ← hcg, map_mul,
      mul_apply_eq_comp, hpth0]
  have e2 : rep189 c (δp (u, m ++ [f])) = J (rep189 c (δp (u, m))) := by
    rw [← hpth, ← mul_apply_eq_comp, ← map_mul, hcc, apply_cons_eq cc hbc, ← hcc, map_mul,
      mul_apply_eq_comp, hpth0]
  have hpath' : IsPath src189 rng189 u (m ++ [f]) :=
    hm.append (by rw [hz]; exact ⟨hf, trivial⟩)
  have hend' : endp rng189 u (m ++ [f]) = rng189 f := by rw [endp_append, hz]; rfl
  have h1 := hmu u (m ++ [f]) hpath' hend'
  rw [e2, hlam u m hm hz, map_smul, e1] at h1
  have h2 : (lam - mu) • J (rep189 g (δp (u, m))) = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd (hJinj (h.trans (map_zero J).symm)) hne

/-- **`Z(gRg) = ℚ g`** for every idempotent `g` of `R_189`. -/
theorem exists_smul_eq : ∃ r : ℚ, c = r • g := by
  classical
  choose Λ hΛ using exists_scalar hg hc
  have hgen := exists_finsupp_of_ckHom S189 rep189 rep189_pv rep189_pe rep189_ps
    adjoin_gens_eq_top
  have link : ∀ u m u' m', IsPath src189 rng189 u m → IsPath src189 rng189 u' m' →
      rep189 g (δp (u, m)) ≠ 0 → rep189 g (δp (u', m')) ≠ 0 →
      Λ (endp rng189 u m) = Λ (endp rng189 u' m') := by
    intro u m u' m' hm hm' hne hne'
    obtain ⟨cg, hcg⟩ := hgen (g * S189.pth u m)
    obtain ⟨cc, hcc⟩ := hgen (c * S189.pth u m)
    obtain ⟨cg', hcg'⟩ := hgen (g * S189.pth u' m')
    obtain ⟨cc', hcc'⟩ := hgen (c * S189.pth u' m')
    obtain ⟨f₀, f₂, hf₀, hf₂, hrng, hn₀, hn₂⟩ := strongDD_189 (endp rng189 u m)
      (endp rng189 u' m') (ghostLists cg ∪ ghostLists cc ∪ ghostLists cg' ∪ ghostLists cc')
    have h1 := scalar_eq_of_edge hm rfl hne (hΛ _) hf₀ (hΛ (rng189 f₀)) hcg hcc
      (fun h => hn₀ (by simp [h])) (fun h => hn₀ (by simp [h]))
    have h2 := scalar_eq_of_edge hm' rfl hne' (hΛ _) hf₂ (hΛ (rng189 f₂)) hcg' hcc'
      (fun h => hn₂ (by simp [h])) (fun h => hn₂ (by simp [h]))
    rw [h1, h2, hrng]
  have key : ∀ r : ℚ, (∀ u m, IsPath src189 rng189 u m → rep189 g (δp (u, m)) ≠ 0 →
      Λ (endp rng189 u m) = r) → c = r • g := by
    intro r hr
    by_contra hne
    obtain ⟨u, m, hm, hne'⟩ := exists_path_apply_ne_zero S189 rep189 rep189_pv rep189_pe
      rep189_ps adjoin_gens_eq_top (sub_ne_zero.2 hne)
    apply hne'
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hΛ _ u m hm rfl]
    by_cases h0 : rep189 g (δp (u, m)) = 0
    · rw [h0, smul_zero, smul_zero, sub_zero]
    · rw [hr u m hm h0, sub_self]
  by_cases hact : ∃ u₀ m₀, IsPath src189 rng189 u₀ m₀ ∧ rep189 g (δp (u₀, m₀)) ≠ 0
  · obtain ⟨u₀, m₀, hm₀, hne₀⟩ := hact
    exact ⟨_, key _ fun u m hm hne => link u m u₀ m₀ hm hm₀ hne hne₀⟩
  · push Not at hact
    exact ⟨0, key 0 fun u m hm hne => absurd (hact u m hm) hne⟩

end Corner

/-- **`RING_000189` is compressible** (`PROP_000144`): every corner `gRg` has centre `ℚ g`. -/
@[dart_ring_property]
theorem P_144_R_189 : P_144 R_189 :=
  CornerScalar.P_144_of_scalar (k := ℚ) fun _ hg _ hc => exists_smul_eq hg hc

end R_189

end DartLean
