module

public import DartLean.Slop.Rings.R_83.Properties
public import DartLean.Slop.Rings.R_83.P_16
public import DartLean.Slop.Rings.R_83.RightInjective
public import DartLean.Slop.Dimension.ClassicalKrullChain

@[expose] public section

/-! # Classical Krull dimension of `RING_000083`: `2`

`A = S(C, F)` (`R_83`), `e = E₀₀(1)`, `ψ : A ↠ F((X))` the symbol, `θ : C ↠ Q = End_{F'}(V) ⧸ finite
rank` (`R_83.toQ`, `Q` simple).  The prime ideals are exactly

  `0 ⊊ P₁ = {x | θ((r x s)₀₀) = 0 ∀ r s} ⊊ M = ker ψ`.

* `ψ x ≠ 0` puts `e` in `A x A` (`c x ≡ 1` modulo rows vanishing past `N`, so
  `E_{0N} c x E_{N0} = e`); and `e` generates `M` (`x ∈ M` is `∑_{i<N} E_{i0} e E_{0i} x`).  So a
  prime containing `e` is `M`, which is prime as `A / M ≅ F((X))`.
* `P₁` is prime because `Q` is simple, hence prime, and `(X (c E₀₀) Y)₀₀ = X₀₀ c Y₀₀`.
* A nonzero prime `P ∌ e` contains `ε = E₀₀(eₙ)` (`ε r x s ε = κ ε` with `κ ≠ 0` in the prime ring
  `A`), hence `E₀₀(k)` for every finite-rank `k ∈ C` (`k = ∑ rk1(ψᵢ, wᵢ)`, and
  `rk1(ψ, w) = rk1(φ₀, w) eₙ rk1(ψ, v₀)`).  So `P ⊇ e P₁ e`, whence `P ⊇ P₁` by primeness; and
  `P ⊆ P₁`, since otherwise `{c | E₀₀(c) ∈ P}` maps onto a nonzero, hence full, ideal of `Q`,
  giving `E₀₀(1) ∈ P`.
-/

universe u

namespace DartLean

namespace R_83

open SterS R_83.SterSMU R_83 Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-! ### Finite rank in `C` -/

theorem isFinRank_incl_of_mem {g : S' F'} (hg : g ∈ EndModFin.I F') :
    IsFinRank (incl (F := F) g) := by
  have hfg : (LinearMap.range g).FG := mem_finiteRankIdeal.mp hg
  have : Module.Finite F' (LinearMap.range g) := Module.Finite.iff_fg.mpr hfg
  have h2 : Module.Finite F (LinearMap.range g) := Module.Finite.trans F' _
  unfold IsFinRank
  exact h2

theorem isFinRank_of_toQ_eq_zero {c : C F F'} (hc : toQ c = 0) : IsFinRank (cEnd c) := by
  have hg : gOf c ∈ EndModFin.I F' := EndModFin.mk_eq_zero_iff.mp hc
  have h := (isFinRank_cEnd_sub_gOf c).add (isFinRank_incl_of_mem (F := F) hg)
  convert h using 1
  ext v
  simp

theorem toQ_eq_zero_of_isFinRank {c : C F F'} (hc : IsFinRank (cEnd c)) : toQ c = 0 := by
  change EndModFin.mk F' (gOf c) = 0
  rw [mk_gOf_eq (g := 0), map_zero]
  convert hc using 1
  exact LinearMap.ext fun v => by simp [incl_zero]

theorem eLast_eq_smulRight : eLast F F' = (phiE F F').smulRight (vE F F') :=
  LinearMap.ext fun z => eLast_apply z

theorem toQ_eLastC : toQ (eLastC (F := F) (F' := F')) = 0 := by
  refine toQ_eq_zero_of_isFinRank ?_
  rw [cEnd_eLastC, eLast_eq_smulRight]
  exact isFinRank_smulRight _ _

/-- `rk1(ψ, w) = rk1(φ₀, w) eₙ rk1(ψ, v₀)`. -/
theorem rk1_eq_mul_eLastC_mul (ψ : Dual F (V F')) {w : V F'} (hw : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') w = w) :
    rk1 ψ w = rk1 (phiE F F') w * eLastC * rk1 ψ (vE F F') := by
  refine cEnd_injective (LinearMap.ext fun v => ?_)
  rw [cEnd_mul, cEnd_mul, mul_apply_eq_comp, mul_apply_eq_comp, cEnd_eLastC,
    cEnd_rk1_apply ψ _ hw, cEnd_rk1_apply ψ _ f1S_vE, map_smul, eLast_apply, phiE_vE, one_smul,
    map_smul, cEnd_rk1_apply _ _ hw, f1S_vE, phiE_vE, one_smul]

/-- A finite-rank element of `C` is a finite sum of `rk1(ψᵢ, wᵢ)` with `wᵢ ∈ f₁V`. -/
theorem exists_sum_rk1 {k : C F F'} (hk : IsFinRank (cEnd k)) :
    ∃ (n : ℕ) (ψ : Fin n → Dual F (V F')) (w : Fin n → V F'),
      (∀ i, DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (w i) = w i) ∧ k = ∑ i, rk1 (ψ i) (w i) := by
  have : FiniteDimensional F (LinearMap.range (cEnd k)) := hk
  have : Module.Free F (LinearMap.range (cEnd k)) := Module.Free.of_divisionRing F
    (LinearMap.range (cEnd k))
  set b := Module.finBasis F (LinearMap.range (cEnd k))
  refine ⟨_, fun i => (b.coord i).comp (cEnd k).rangeRestrict, fun i => (b i : V F'),
    fun i => ?_, ?_⟩
  · change DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (b i : V F') = b i
    obtain ⟨v, hv⟩ := (b i).property
    rw [← hv, f1S_cEnd_apply]
  · refine cEnd_injective (LinearMap.ext fun v => ?_)
    rw [cEnd_sum_apply]
    have hsum := b.sum_repr ((cEnd k).rangeRestrict v)
    have h2 := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at h2
    rw [← cEnd_f1S_apply k v]
    conv_lhs => rw [show cEnd k (DartLean.Ster2014.CornerRingClean.fS v) = ((cEnd k).rangeRestrict (DartLean.Ster2014.CornerRingClean.fS v) : V F') from rfl]
    rw [← (b.sum_repr ((cEnd k).rangeRestrict (DartLean.Ster2014.CornerRingClean.fS v))), Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (b i : V F') = b i := by
      obtain ⟨v, hv⟩ := (b i).property
      rw [← hv, f1S_cEnd_apply]
    rw [cEnd_rk1_apply _ _ hw]
    rfl

/-! ### Matrix units in `S(C, F)` -/

/-- `e = E₀₀(1)`. -/
noncomputable abbrev e00 : SC F F' := mu 1 0 0

theorem mu_mul_mul_mu (c d : C F F') (x : SC F F') (i j k l : ℕ) :
    mu c i j * x * mu d k l = mu (c * entry x.val j k * d) i l :=
  Subtype.ext (muAt_mul_mul_muAt c d x.val i j k l)

theorem entry_mul_mu_mul (a b : SC F F') (c : C F F') :
    entry (a * mu c 0 0 * b).val 0 0 = entry a.val 0 0 * (c * entry b.val 0 0) :=
  entry_mul_muAt_mul a.val b.val c 0 0 0 0

theorem mu_zero' (i j : ℕ) : mu (0 : C F F') i j = 0 := Subtype.ext (muAt_zero i j)

theorem mu_sub (c d : C F F') (i j : ℕ) : mu (c - d) i j = mu c i j - mu d i j := by
  rw [eq_sub_iff_add_eq, mu_add, sub_add_cancel]

theorem mu_sum (s : Finset ℕ) (c : ℕ → C F F') (i j : ℕ) :
    mu (∑ k ∈ s, c k) i j = ∑ k ∈ s, mu (c k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mu_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← mu_add, ih]

theorem mu_fin_sum {n : ℕ} (c : Fin n → C F F') (i j : ℕ) :
    mu (∑ k, c k) i j = ∑ k, mu (c k) i j := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [mu_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← mu_add, ih]

/-- **`E₀₀(k) ∈ P` for finite-rank `k`**, once `ε = E₀₀(eₙ) ∈ P`. -/
theorem mu_mem_of_eps_mem {P : TwoSidedIdeal (SC F F')} (hε : eps F F' ∈ P) {k : C F F'}
    (hk : IsFinRank (cEnd k)) : mu k 0 0 ∈ P := by
  obtain ⟨n, ψ, w, hw, rfl⟩ := exists_sum_rk1 hk
  rw [mu_fin_sum]
  refine sum_mem fun i _ => ?_
  rw [rk1_eq_mul_eLastC_mul _ (hw i)]
  have : mu (rk1 (phiE F F') (w i) * eLastC * rk1 (ψ i) (vE F F')) 0 0 =
      mu (rk1 (phiE F F') (w i)) 0 0 * eps F F' * mu (rk1 (ψ i) (vE F F')) 0 0 := by
    rw [eps, mu_mul_mu, ite_eq_left rfl, mu_mul_mu, ite_eq_left rfl]
  rw [this]
  exact P.mul_mem_right _ _ (P.mul_mem_left _ _ hε)

/-! ### The symbol and `M = ker ψ` -/

/-- The symbol `ψ : S(C, F) ↠ F((X))`. -/
noncomputable abbrev psi : SC F F' →+* LaurentSeries F := SterS.symbol (C F F') F

theorem entry_e00 : entry (e00 (F := F) (F' := F')).val 0 0 = 1 := by
  change entry (muAt (1 : C F F') 0 0) 0 0 = 1
  simp

theorem e00_mul_mul_e00 (x : SC F F') :
    e00 * x * e00 = mu (entry x.val 0 0) 0 0 := by
  rw [mu_mul_mul_mu, one_mul, mul_one]

/-- **`ψ x ≠ 0` puts `e` in `A x A`.** -/
theorem exists_mul_mul_eq_e00 {x : SC F F'} (hx : psi x ≠ 0) :
    ∃ r s : SC F F', r * x * s = e00 := by
  obtain ⟨c, hc⟩ := SterS.symbol_surjective (A := C F F') (F := F) (psi x)⁻¹
  have h0 : psi (c * x - 1) = 0 := by
    rw [RingHom.map_sub, RingHom.map_mul, hc, inv_mul_cancel₀ hx, RingHom.map_one, sub_self]
  obtain ⟨N, hN⟩ := (SterS.symbol_eq_zero_iff _).mp h0
  refine ⟨mu 1 0 N * c, mu 1 N 0, ?_⟩
  rw [mul_assoc (mu 1 0 N), mu_mul_mul_mu, one_mul, mul_one]
  congr 1
  have h1 : entry ((c * x - 1 : SC F F') : E (C F F')) N N = 0 := hN.entry le_rfl N
  have h2 : ((c * x : SC F F') : E (C F F')) = ((c * x - 1 : SC F F') : E (C F F')) +
      ((1 : SC F F') : E (C F F')) := by
    rw [← Subring.coe_add, sub_add_cancel]
  rw [h2, entry_add, h1, zero_add]
  change entry (1 : E (C F F')) N N = 1
  rw [entry_one, ite_eq_left rfl]

/-- Rows vanishing past `N`: `x = ∑_{i<N} E_{ii} x`. -/
theorem eq_sum_mu_mul {x : SC F F'} {N : ℕ} (hN : RowsVanish N (x : E (C F F'))) :
    x = ∑ i ∈ Finset.range N, mu 1 i i * x := by
  refine Subtype.ext (ext_entry fun a b => ?_)
  rw [R_83.SterSMU.coe_sum, entry_sum]
  have key : ∀ i, entry ((mu 1 i i * x : SC F F') : E (C F F')) a b =
      if a = i then entry x.val a b else 0 := by
    intro i
    have := entry_mul_muAt_mul (1 : E (C F F')) x.val (1 : C F F') i i a b
    rw [one_mul] at this
    change entry (muAt 1 i i * x.val) a b = _
    rw [this, entry_one, one_mul]
    split_ifs with h1 h2 h2
    · subst h2; rw [one_mul]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_mul]
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hN.entry (by simpa using h) b

variable (F F') in
/-- `M = ker ψ`. -/
noncomputable def idealM : TwoSidedIdeal (SC F F') := TwoSidedIdeal.ker (psi (F := F) (F' := F'))

theorem mem_idealM {x : SC F F'} : x ∈ idealM F F' ↔ psi x = 0 := TwoSidedIdeal.mem_ker _

theorem e00_mem_idealM : (e00 : SC F F') ∈ idealM F F' := by
  rw [mem_idealM, SterS.symbol_eq_zero_iff]
  exact ⟨1, rowsVanish_muAt 1 0 0⟩

theorem eq_top_of_one_mem {P : TwoSidedIdeal (SC F F')} (h : (1 : SC F F') ∈ P) : P = ⊤ :=
  eq_top_iff.mpr fun x _ => by simpa using P.mul_mem_left x 1 h

theorem isPrimeIdeal_idealM : IsPrimeIdeal (idealM F F') := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have := (mem_idealM (F := F) (F' := F')).mp (h ▸ TwoSidedIdeal.mem_top _ : (1 : SC F F') ∈ _)
    rw [map_one] at this
    exact one_ne_zero this
  · have := (mem_idealM (F := F) (F' := F')).mp (hab 1)
    rw [mul_one, map_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (mem_idealM.mpr h)
    · exact Or.inr (mem_idealM.mpr h)

theorem isPrimeIdeal_bot : IsPrimeIdeal (⊥ : TwoSidedIdeal (SC F F')) := by
  refine ⟨bot_ne_top, fun a b hab => ?_⟩
  simp only [TwoSidedIdeal.mem_bot] at hab ⊢
  exact prime a b hab

/-! ### `P₁` -/

variable (F F') in
/-- `P₁ = {x | θ((r x s)₀₀) = 0 for all r, s}`. -/
noncomputable def idealP1 : TwoSidedIdeal (SC F F') :=
  TwoSidedIdeal.mk' {x | ∀ r s : SC F F', toQ (entry (r * x * s).val 0 0) = 0}
    (fun r s => by rw [mul_zero, zero_mul]; exact map_zero _)
    (fun {x y} hx hy r s => by
      rw [mul_add, add_mul, Subring.coe_add, entry_add, map_add, hx, hy, add_zero])
    (fun {x} hx r s => by
      rw [mul_neg, neg_mul, Subring.coe_neg, entry_neg, map_neg, hx, neg_zero])
    (fun {x y} hy r s => by rw [← mul_assoc r]; exact hy _ _)
    (fun {x y} hx r s => by rw [show r * (x * y) * s = r * x * (y * s) by noncomm_ring]; exact hx _ _)

theorem mem_idealP1 {x : SC F F'} :
    x ∈ idealP1 F F' ↔ ∀ r s : SC F F', toQ (entry (r * x * s).val 0 0) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem e00_notMem_idealP1 : (e00 : SC F F') ∉ idealP1 F F' := fun h => by
  have := mem_idealP1.mp h 1 1
  rw [one_mul, mul_one, entry_e00, map_one] at this
  exact one_ne_zero this

theorem eps_mem_idealP1 : eps F F' ∈ idealP1 F F' := mem_idealP1.mpr fun r s => by
  rw [eps, entry_mul_mu_mul, map_mul, map_mul, toQ_eLastC, zero_mul, mul_zero]

/-- A simple ring is prime. -/
theorem exists_mul_mul_ne_zero_Q {u v : EndModFin.Q F'} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ q, u * q * v ≠ 0 := by
  by_contra h
  push Not at h
  have hmem : u ∈ SocleDiv.lannSpan v := SocleDiv.mem_lannSpan.mpr h
  rcases eq_bot_or_eq_top (SocleDiv.lannSpan v) with hb | ht
  · rw [hb, TwoSidedIdeal.mem_bot] at hmem
    exact hu hmem
  · have := SocleDiv.mem_lannSpan.mp (ht ▸ (TwoSidedIdeal.mem_top _ : (1 : EndModFin.Q F') ∈ ⊤)) 1
    rw [one_mul, one_mul] at this
    exact hv this

theorem isPrimeIdeal_idealP1 : IsPrimeIdeal (idealP1 F F') := by
  refine ⟨fun h => e00_notMem_idealP1 (h ▸ TwoSidedIdeal.mem_top _), fun a b hab => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  rw [mem_idealP1] at ha hb
  push Not at ha hb
  obtain ⟨r, s, hrs⟩ := ha
  obtain ⟨r', s', hrs'⟩ := hb
  obtain ⟨q, hq⟩ := exists_mul_mul_ne_zero_Q hrs hrs'
  obtain ⟨c, rfl⟩ := toQ_surjective (F := F) q
  have := mem_idealP1.mp (hab (s * mu c 0 0 * r')) r s'
  have e : r * (a * (s * mu c 0 0 * r') * b) * s' = (r * a * s) * mu c 0 0 * (r' * b * s') := by
    noncomm_ring
  rw [e, entry_mul_mu_mul, map_mul, map_mul, ← mul_assoc] at this
  exact hq this

theorem idealP1_le_idealM : idealP1 F F' ≤ idealM F F' := by
  intro x hx
  rw [mem_idealM]
  by_contra h
  obtain ⟨r, s, hrs⟩ := exists_mul_mul_eq_e00 h
  have := mem_idealP1.mp hx r s
  rw [hrs, entry_e00, map_one] at this
  exact one_ne_zero this

/-! ### Classification of the primes -/

theorem eps_mem_of_ne_bot {P : TwoSidedIdeal (SC F F')} (hP : P ≠ ⊥) : eps F F' ∈ P := by
  obtain ⟨x, hxP, hx0⟩ : ∃ x ∈ P, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  obtain ⟨r, hr⟩ := exists_eps_mul_ne_zero hx0
  obtain ⟨s, hs⟩ := exists_mul_eps_ne_zero hr
  have e1 : eps F F' * r * x * s * eps F F' = eps F F' * (r * x * s) * eps F F' := by noncomm_ring
  rw [e1, eps_mul_mul_eps] at hs
  have hk : kappa (r * x * s) ≠ 0 := fun h0 => hs (by rw [h0, ← Dhom_apply, map_zero, zero_mul])
  have hmem : eps F F' * (r * x * s) * eps F F' ∈ P :=
    P.mul_mem_right _ _ (P.mul_mem_left _ _ (P.mul_mem_right _ _ (P.mul_mem_left _ _ hxP)))
  rw [eps_mul_mul_eps] at hmem
  have := P.mul_mem_left (D (kappa (r * x * s))⁻¹) _ hmem
  rwa [← mul_assoc, ← Dhom_apply, ← Dhom_apply, ← map_mul, inv_mul_cancel₀ hk, map_one,
    one_mul] at this

theorem eq_idealM_of_e00_mem {P : TwoSidedIdeal (SC F F')} (hP : IsPrimeIdeal P)
    (he : (e00 : SC F F') ∈ P) : P = idealM F F' := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_idealM]
    by_contra h
    obtain ⟨r, s, hrs⟩ := exists_mul_mul_eq_e00 h
    obtain ⟨c, hc⟩ := SterS.symbol_surjective (A := C F F') (F := F) (psi x)⁻¹
    have hM : c * x - 1 ∈ P := by
      obtain ⟨N, hN⟩ := (SterS.symbol_eq_zero_iff (c * x - 1)).mp (by
        change psi (c * x - 1) = 0
        rw [RingHom.map_sub, RingHom.map_mul, hc, inv_mul_cancel₀ h, RingHom.map_one, sub_self])
      rw [eq_sum_mu_mul hN]
      refine sum_mem fun i _ => ?_
      have : (mu 1 i i : SC F F') = mu 1 i 0 * e00 * mu 1 0 i := by
        rw [mu_mul_mu, ite_eq_left rfl, mu_mul_mu, ite_eq_left rfl, one_mul, one_mul]
      rw [this]
      exact P.mul_mem_right _ _ (P.mul_mem_right _ _ (P.mul_mem_left _ _ he))
    have h1 : (1 : SC F F') ∈ P := by
      have := P.sub_mem (P.mul_mem_left c _ hx) hM
      rwa [sub_sub_cancel] at this
    exact hP.1 (eq_top_of_one_mem h1)
  · obtain ⟨N, hN⟩ := (SterS.symbol_eq_zero_iff x).mp (mem_idealM.mp hx)
    rw [eq_sum_mu_mul hN]
    refine sum_mem fun i _ => ?_
    have : (mu 1 i i : SC F F') = mu 1 i 0 * e00 * mu 1 0 i := by
      rw [mu_mul_mu, ite_eq_left rfl, mu_mul_mu, ite_eq_left rfl, one_mul, one_mul]
    rw [this]
    exact P.mul_mem_right _ _ (P.mul_mem_right _ _ (P.mul_mem_left _ _ he))

theorem eq_idealP1 {P : TwoSidedIdeal (SC F F')} (hP : IsPrimeIdeal P)
    (he : (e00 : SC F F') ∉ P) (h0 : P ≠ ⊥) : P = idealP1 F F' := by
  have hε := eps_mem_of_ne_bot h0
  have hcorner : ∀ z : SC F F', toQ (entry z.val 0 0) = 0 → e00 * z * e00 ∈ P := fun z hz => by
    rw [e00_mul_mul_e00]
    exact mu_mem_of_eps_mem hε (isFinRank_of_toQ_eq_zero hz)
  refine le_antisymm (fun x hx => ?_) (fun y hy => ?_)
  · rw [mem_idealP1]
    intro r s
    by_contra hu
    let J : TwoSidedIdeal (EndModFin.Q F') :=
      TwoSidedIdeal.mk' {q | ∃ c : C F F', mu c 0 0 ∈ P ∧ toQ c = q}
        ⟨0, by rw [mu_zero']; exact P.zero_mem, map_zero _⟩
        (fun {_ _} ⟨c, hc, hcq⟩ ⟨d, hd, hdq⟩ =>
          ⟨c + d, by rw [← mu_add]; exact P.add_mem hc hd, by rw [map_add, hcq, hdq]⟩)
        (fun {_} ⟨c, hc, hcq⟩ =>
          ⟨-c, by rw [show -c = 0 - c by abel, mu_sub, mu_zero', zero_sub]; exact P.neg_mem hc,
            by rw [map_neg, hcq]⟩)
        (fun {q _} ⟨c, hc, hcq⟩ => by
          obtain ⟨a, rfl⟩ := toQ_surjective (F := F) q
          refine ⟨a * c, ?_, by rw [map_mul, hcq]⟩
          have : mu (a * c) 0 0 = mu a 0 0 * mu c 0 0 := by rw [mu_mul_mu, ite_eq_left rfl]
          rw [this]
          exact P.mul_mem_left _ _ hc)
        (fun {_ q} ⟨c, hc, hcq⟩ => by
          obtain ⟨a, rfl⟩ := toQ_surjective (F := F) q
          refine ⟨c * a, ?_, by rw [map_mul, hcq]⟩
          have : mu (c * a) 0 0 = mu c 0 0 * mu a 0 0 := by rw [mu_mul_mu, ite_eq_left rfl]
          rw [this]
          exact P.mul_mem_right _ _ hc)
    have hJ : toQ (entry (r * x * s).val 0 0) ∈ J := by
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨_, ?_, rfl⟩
      rw [← e00_mul_mul_e00]
      exact P.mul_mem_right _ _ (P.mul_mem_left _ _ (P.mul_mem_right _ _ (P.mul_mem_left _ _ hx)))
    rcases eq_bot_or_eq_top J with hb | ht
    · rw [hb, TwoSidedIdeal.mem_bot] at hJ
      exact hu hJ
    · obtain ⟨c, hc, hc1⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp
        (ht ▸ (TwoSidedIdeal.mem_top _ : (1 : EndModFin.Q F') ∈ ⊤))
      have hfin : IsFinRank (cEnd (1 - c)) :=
        isFinRank_of_toQ_eq_zero (by rw [map_sub, map_one, hc1, sub_self])
      have := P.add_mem (mu_mem_of_eps_mem hε hfin) hc
      rw [mu_add, sub_add_cancel] at this
      exact he this
  · have h1 : ∀ s, y * s * e00 ∈ P := fun s => by
      refine (hP.2 e00 (y * s * e00) fun r => ?_).resolve_left he
      have e : e00 * r * (y * s * e00) = e00 * (r * y * s) * e00 := by noncomm_ring
      rw [e]
      exact hcorner _ (by simpa using mem_idealP1.mp hy r s)
    exact (hP.2 y e00 h1).resolve_right he

theorem prime_cases {P : TwoSidedIdeal (SC F F')} (hP : IsPrimeIdeal P) :
    P = ⊥ ∨ P = idealP1 F F' ∨ P = idealM F F' := by
  by_cases he : (e00 : SC F F') ∈ P
  · exact Or.inr (Or.inr (eq_idealM_of_e00_mem hP he))
  · by_cases h0 : P = ⊥
    · exact Or.inl h0
    · exact Or.inr (Or.inl (eq_idealP1 hP he h0))

/-- **Classical Krull dimension of `S(C, F)`: `2`.** -/
theorem ringClassicalKrullDim_eq_two : ringClassicalKrullDim (SC F F') = 2 := by
  have h01 : (⊥ : TwoSidedIdeal (SC F F')) < idealP1 F F' :=
    bot_lt_iff_ne_bot.mpr fun h => eps_ne_zero (F := F) (F' := F')
      ((TwoSidedIdeal.mem_bot _).mp (h ▸ eps_mem_idealP1))
  have h12 : idealP1 F F' < idealM F F' :=
    lt_of_le_of_ne idealP1_le_idealM fun h => e00_notMem_idealP1 (h ▸ e00_mem_idealM)
  refine ringClassicalKrullDim_eq_of_primes_chain (n := 2) ![⊥, idealP1 F F', idealM F F']
    (Fin.strictMono_iff_lt_succ.mpr fun i => ?_) (fun k => ?_) (fun P hP => ?_)
  · fin_cases i
    · exact h01
    · exact h12
  · fin_cases k
    · exact isPrimeIdeal_bot
    · exact isPrimeIdeal_idealP1
    · exact isPrimeIdeal_idealM
  · rcases prime_cases hP with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

end R_83

end DartLean
