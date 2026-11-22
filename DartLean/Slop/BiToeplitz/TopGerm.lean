module

public import DartLean.Slop.BiToeplitz.Small
public import DartLean.Slop.BiToeplitz.Germ

@[expose] public section

/-! # The bi-Toeplitz model: the residue pairing and the top germ

Part of the proof that the bi-Toeplitz ring `Q` is von Neumann regular.

* `RegQ.pairS S p = [t⁻¹](p / S)`, computed as `(p % S).coeff (deg S - 1) / lc S`;
  `RegQ.res_div_mul`: if `S ∣ χ_k` then `res_k ((χ_k / S) p) = pairS S p`.  With `hornerS S j = ⌊S/t^(j+1)⌋`
  the pairing is a perfect duality between `1, t, …, t^(N-1)` and `hS S 0, …, hS S (N-1)`
  (`RegQ.pairS_X_pow_mul_hornerS`, `N = deg S`), and every `a` is `∑ⱼ pairS S (tʲ a) · hornerS S j` modulo `S`
  (`RegQ.dvd_sub_sum_hornerS`).
* `RegQ.TopGerm q` — the **top germ** of `q`: a fixed nonzero `G` such that for all `S ≠ 0`, `w`,
  eventually `q (χ/S · w) = χ/(S G) · w₁` (top vectors go to top vectors) and
  `μ_{χ/S · w} ∘ q = μ_{χ/(S G) · w₂}` (bottom functionals go to bottom functionals).  Every
  element of `Q` has a top germ (`RegQ.topGerm_of_mem_Q`).
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

namespace RegQ

variable {K : Type*} [Field K]

/-! ### The pairing `pairS S p = [t⁻¹](p / S)` -/

/-- `pairS S p = [t⁻¹](p / S) = (p % S).coeff (deg S - 1) / lc S`, as a linear functional. -/
noncomputable def pairS (S : K[X]) : K[X] →ₗ[K] K :=
  S.leadingCoeff⁻¹ • (lcoeff K (S.natDegree - 1) ∘ₗ modByMonicHom (S * Polynomial.C S.leadingCoeff⁻¹))

theorem pairS_apply (S p : K[X]) :
    pairS S p = (p % S).coeff (S.natDegree - 1) * S.leadingCoeff⁻¹ := by
  simp [pairS, mod_def, mul_comm]

theorem pairS_eq_of_dvd_sub {S p q : K[X]} (h : S ∣ p - q) : pairS S p = pairS S q := by
  rw [pairS_apply, pairS_apply, mod_eq_of_dvd_sub h]

theorem pairS_of_degree_lt {S p : K[X]} (hS : S ≠ 0) (h : p.degree < S.degree) :
    pairS S p = p.coeff (S.natDegree - 1) * S.leadingCoeff⁻¹ := by
  rw [pairS_apply, (mod_eq_self_iff hS).2 h]

theorem pairS_mul_self (S q : K[X]) : pairS S (S * q) = 0 := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [pairS_apply]
  rw [pairS_eq_of_dvd_sub (q := 0) (by simp), map_zero]

/-- `natDegree (S / t^(j+1)) + j + 1 = natDegree S` and `lc (S / t^(j+1)) = lc S`. -/
theorem natDegree_div_X_pow {S : K[X]} {j : ℕ} (hj : j < S.natDegree) :
    (S / X ^ (j + 1)).natDegree + (j + 1) = S.natDegree ∧
      (S / X ^ (j + 1)).leadingCoeff = S.leadingCoeff := by
  have hS : S ≠ 0 := by rintro rfl; simp at hj
  have hX : (X ^ (j + 1) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have e := EuclideanDomain.div_add_mod S (X ^ (j + 1))
  set h := S / X ^ (j + 1)
  set ρ := S % X ^ (j + 1)
  have hρ : ρ.degree < (S.natDegree : WithBot ℕ) := by
    refine (degree_mod_lt _ hX).trans_le ?_
    rw [degree_X_pow]; exact_mod_cast hj
  have hρ' : ρ.degree < S.degree := by rwa [degree_eq_natDegree hS]
  have eh : X ^ (j + 1) * h = S - ρ := by rw [← e]; ring
  have h1 : (S - ρ).natDegree = S.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (natDegree_lt_of_degree_lt hρ (by omega))
  have h2 : (S - ρ).leadingCoeff = S.leadingCoeff := leadingCoeff_sub_of_degree_lt hρ'
  have hh : h ≠ 0 := by
    intro h0; rw [h0, mul_zero] at eh
    have : S = ρ := (sub_eq_zero.1 eh.symm)
    rw [this] at hρ'; exact lt_irrefl _ hρ'
  rw [← eh, natDegree_mul hX hh, natDegree_X_pow] at h1
  rw [← eh, leadingCoeff_mul, leadingCoeff_X_pow, one_mul] at h2
  exact ⟨by omega, h2⟩

/-- The "Horner" vectors `hornerS S j = ⌊S / t^(j+1)⌋`. -/
noncomputable def hornerS (S : K[X]) (j : ℕ) : K[X] := S / X ^ (j + 1)

theorem degree_hornerS_lt {S : K[X]} (hS0 : S ≠ 0) (j : ℕ) : (hornerS S j).degree < S.degree := by
  refine (degree_div_lt hS0 ?_).trans_le le_rfl
  rw [degree_X_pow]; exact_mod_cast Nat.succ_pos j

/-- **Duality** `pairS S (tⁱ · hornerS S j) = δᵢⱼ` for `i, j < deg S`. -/
theorem pairS_X_pow_mul_hornerS {S : K[X]} {i j : ℕ} (hi : i < S.natDegree) (hj : j < S.natDegree) :
    pairS S (X ^ i * hornerS S j) = if i = j then 1 else 0 := by
  have hS0 : S ≠ 0 := by rintro rfl; simp at hj
  obtain ⟨hdeg, hlc⟩ := natDegree_div_X_pow hj
  have hlcS : S.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hS0
  have hh : hornerS S j ≠ 0 := by
    intro h0; rw [hornerS] at h0; rw [h0, leadingCoeff_zero] at hlc; exact hlcS hlc.symm
  rcases le_or_gt i j with hij | hij
  · have hlt : (X ^ i * hornerS S j).degree < S.degree := by
      rw [degree_eq_natDegree hS0, degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hh),
        natDegree_mul (pow_ne_zero _ X_ne_zero) hh, natDegree_X_pow]
      exact_mod_cast (by unfold hornerS; omega)
    rw [pairS_of_degree_lt hS0 hlt, coeff_X_pow_mul' , ite_eq_left (by omega)]
    rcases eq_or_ne i j with rfl | hne
    · rw [ite_eq_left rfl, show S.natDegree - 1 - i = (hornerS S i).natDegree by unfold hornerS; omega,
        coeff_natDegree, hornerS, hlc, mul_inv_cancel₀ hlcS]
    · rw [ite_eq_right hne, coeff_eq_zero_of_natDegree_lt (by unfold hornerS; omega), zero_mul]
  · -- `tⁱ h ≡ - t^(i-j-1) ρ (mod S)` with `deg ρ ≤ j`
    have e := EuclideanDomain.div_add_mod S (X ^ (j + 1))
    set ρ := S % X ^ (j + 1)
    have hX : (X ^ (j + 1) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hρ : ρ.natDegree ≤ j := by
      rcases eq_or_ne ρ 0 with h0 | h0
      · rw [h0]; simp
      have := natDegree_lt_natDegree h0 (degree_mod_lt S hX)
      rw [natDegree_X_pow] at this; omega
    have hcong : S ∣ X ^ i * hornerS S j - (-(X ^ (i - j - 1) * ρ)) := by
      refine ⟨X ^ (i - j - 1), ?_⟩
      have : (X : K[X]) ^ i = X ^ (i - j - 1) * X ^ (j + 1) := by rw [← pow_add]; congr 1; omega
      rw [this, hornerS]
      linear_combination X ^ (i - j - 1) * e
    rw [pairS_eq_of_dvd_sub hcong, ite_eq_right (by omega)]
    have hd : (-(X ^ (i - j - 1) * ρ)).natDegree ≤ i - 1 := by
      rw [natDegree_neg]
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_X_pow]; omega
    rcases eq_or_ne (-(X ^ (i - j - 1) * ρ)) 0 with h0 | h0
    · rw [h0, map_zero]
    have hlt : (-(X ^ (i - j - 1) * ρ)).degree < S.degree := by
      rw [degree_eq_natDegree hS0, degree_eq_natDegree h0]; exact_mod_cast (by omega)
    rw [pairS_of_degree_lt hS0 hlt, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- **Nondegeneracy**: `v` with `deg v < deg S` pairing to zero with all `tˡ`, `l < deg S`, is `0`. -/
theorem eq_zero_of_pairS {S v : K[X]} (hS0 : S ≠ 0) (hv : v.degree < S.degree)
    (h : ∀ l < S.natDegree, pairS S (X ^ l * v) = 0) : v = 0 := by
  by_contra hv0
  have hn : v.natDegree < S.natDegree := natDegree_lt_natDegree hv0 hv
  have := h (S.natDegree - 1 - v.natDegree) (by omega)
  have hX := pow_ne_zero (S.natDegree - 1 - v.natDegree) (X_ne_zero (R := K))
  have hlt : (X ^ (S.natDegree - 1 - v.natDegree) * v).degree < S.degree := by
    rw [degree_eq_natDegree hS0, degree_eq_natDegree (mul_ne_zero hX hv0), natDegree_mul hX hv0,
      natDegree_X_pow]; exact_mod_cast (by omega)
  rw [pairS_of_degree_lt hS0 hlt, coeff_X_pow_mul', ite_eq_left (by omega),
    show S.natDegree - 1 - (S.natDegree - 1 - v.natDegree) = v.natDegree by omega,
    coeff_natDegree] at this
  exact (mul_ne_zero (leadingCoeff_ne_zero.2 hv0) (inv_ne_zero (leadingCoeff_ne_zero.2 hS0))) this

/-- **Expansion**: `a ≡ ∑_{j < deg S} pairS S (tʲ a) · hornerS S j (mod S)`. -/
theorem dvd_sub_sum_hornerS {S : K[X]} (hS0 : S ≠ 0) (a : K[X]) :
    S ∣ a - ∑ j : Fin S.natDegree, pairS S (X ^ (j : ℕ) * a) • hornerS S j := by
  set N := S.natDegree
  set r := a % S
  have ea := EuclideanDomain.div_add_mod a S
  have hpr : ∀ l, pairS S (X ^ l * a) = pairS S (X ^ l * r) := fun l =>
    pairS_eq_of_dvd_sub ⟨X ^ l * (a / S), by linear_combination (-X ^ l) * ea⟩
  set v := r - ∑ j : Fin N, pairS S (X ^ (j : ℕ) * r) • hornerS S j
  have hv : v.degree < S.degree := by
    have hmem : v ∈ degreeLT K N := by
      refine sub_mem (mem_degreeLT.2 ?_) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (mem_degreeLT.2 ?_))
      · rw [← degree_eq_natDegree hS0]; exact degree_mod_lt _ hS0
      · rw [← degree_eq_natDegree hS0]; exact degree_hornerS_lt hS0 _
    rw [degree_eq_natDegree hS0]; exact mem_degreeLT.1 hmem
  have hv0 : v = 0 := by
    refine eq_zero_of_pairS hS0 hv fun l hl => ?_
    simp only [v, mul_sub, Finset.mul_sum, mul_smul_comm, map_sub, map_sum, map_smul,
      pairS_X_pow_mul_hornerS hl (Fin.is_lt _), smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (⟨l, hl⟩ : Fin N)]
    · simp
    · intro b _ hb; rw [ite_eq_right]; intro h; exact hb (Fin.ext h.symm)
    · simp
  refine ⟨a / S, ?_⟩
  have : a - ∑ j : Fin N, pairS S (X ^ (j : ℕ) * a) • hornerS S j = (a - r) + v := by
    simp only [v, hpr]; ring
  rw [this, hv0, add_zero]
  linear_combination (-1 : K[X]) * ea

/-! ### Exact division helpers -/

theorem div_mul_eq_of_dvd {S p : K[X]} (hS : S ∣ p) (hS0 : S ≠ 0) : p / S * S = p := by
  obtain ⟨c, rfl⟩ := hS; rw [mul_div_cancel_left₀ _ hS0, mul_comm]

/-- If `S G ∣ χ` then `χ / S = χ / (S G) · G`. -/
theorem div_eq_div_mul_mul {S G p : K[X]} (h : S * G ∣ p) (hS : S ≠ 0) (hG : G ≠ 0) :
    p / S = p / (S * G) * G := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hS hG), mul_assoc, mul_div_cancel_left₀ _ hS, mul_comm]

section Chi

variable (C : ChiData K)

theorem natDegree_χ_div {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) :
    (C.χ k / S).natDegree + S.natDegree = k := by
  obtain ⟨c, hc⟩ := hS
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hc)
  have hc0 : c ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hc)
  rw [hc, mul_div_cancel_left₀ _ hS0]
  have := C.natDegree_χ k
  rw [hc, natDegree_mul hS0 hc0] at this; omega

theorem leadingCoeff_χ_div {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) :
    (C.χ k / S).leadingCoeff = S.leadingCoeff⁻¹ := by
  obtain ⟨c, hc⟩ := hS
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hc)
  rw [hc, mul_div_cancel_left₀ _ hS0]
  have h1 := (C.monic_χ k).leadingCoeff
  rw [hc, leadingCoeff_mul] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

/-- `deg ((χ/S) · r) < k` when `S ∣ χ_k` and `deg r < deg S`. -/
theorem degree_χ_div_mul_lt {S r : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (hr : r.degree < S.degree) :
    (C.χ k / S * r).degree < k := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hS)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hq : C.χ k / S ≠ 0 := by
    intro h0; have := leadingCoeff_χ_div C hS; rw [h0] at this; simp at this
    exact hS0 (leadingCoeff_eq_zero.1 this.symm)
  have h1 := natDegree_χ_div C hS
  have h2 := natDegree_lt_natDegree hr0 hr
  rw [degree_eq_natDegree (mul_ne_zero hq hr0), natDegree_mul hq hr0]
  exact_mod_cast (by omega)

/-- **`res_k ((χ_k / S) p) = pairS S p`** when `S ∣ χ_k`. -/
theorem res_div_mul {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (p : K[X]) :
    C.res k (C.χ k / S * p) = pairS S p := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hS)
  have ep := EuclideanDomain.div_add_mod p S
  have e : C.χ k / S * p = C.χ k / S * (p % S) + C.χ k / S * S * (p / S) := by
    linear_combination (-(C.χ k / S)) * ep
  rw [div_mul_eq_of_dvd hS hS0] at e
  rw [e, map_add, C.res_χ_mul, add_zero, pairS_eq_of_dvd_sub (q := p % S)
    ⟨p / S, by linear_combination (-1 : K[X]) * ep⟩]
  set r := p % S
  have hr : r.degree < S.degree := degree_mod_lt _ hS0
  rw [C.res_of_degree_lt (degree_χ_div_mul_lt C hS hr), pairS_of_degree_lt hS0 hr]
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  have h1 := natDegree_χ_div C hS
  have h2 := natDegree_lt_natDegree hr0 hr
  rw [show k - 1 = (C.χ k / S).natDegree + (S.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega), coeff_natDegree, leadingCoeff_χ_div C hS,
    mul_comm]

/-- `μ_{χ/S · w} f = pairS S (w f)` when `S ∣ χ_k`. -/
theorem μ_div_mul_apply {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (w : K[X]) (f : V K k) :
    C.μ k (C.χ k / S * w) f = pairS S (w * toPoly f) := by
  rw [ChiData.μ_apply, mul_assoc, res_div_mul C hS]

theorem μ_div_mul_toV {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (w p : K[X]) :
    C.μ k (C.χ k / S * w) (C.toV k p) = pairS S (w * p) := by
  rw [ChiData.μ_toV, mul_assoc, res_div_mul C hS]

theorem toV_div_mul_mod {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (w : K[X]) :
    C.toV k (C.χ k / S * w) = C.toV k (C.χ k / S * (w % S)) := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hS)
  refine C.toV_eq_of_dvd_sub ⟨w / S, ?_⟩
  have ew := EuclideanDomain.div_add_mod w S
  conv_rhs => rw [← div_mul_eq_of_dvd hS hS0]
  linear_combination (-(C.χ k / S)) * ew

theorem μ_div_mul_mod {S : K[X]} {k : ℕ} (hS : S ∣ C.χ k) (w : K[X]) :
    C.μ k (C.χ k / S * w) = C.μ k (C.χ k / S * (w % S)) := by
  have hS0 : S ≠ 0 := by rintro rfl; exact C.χ_ne_zero k (by simpa using hS)
  refine C.μ_eq_of_dvd_sub ⟨w / S, ?_⟩
  have ew := EuclideanDomain.div_add_mod w S
  conv_rhs => rw [← div_mul_eq_of_dvd hS hS0]
  linear_combination (-(C.χ k / S)) * ew

theorem eventually_dvd {S : K[X]} (hS : S ≠ 0) : ∀ᶠ k in atTop, S ∣ C.χ k :=
  (C.eventually_dvd_χ hS 1).mono fun _ h => by simpa using h

/-! ### The top germ -/

/-- The top germ of `q`. -/
def TopGerm (q : B K) : Prop :=
  ∃ G : K[X], G ≠ 0 ∧ ∀ S w : K[X], S ≠ 0 → ∃ w₁ w₂ : K[X],
    (∀ᶠ k in atTop, q k (C.toV k (C.χ k / S * w)) = C.toV k (C.χ k / (S * G) * w₁)) ∧
    (∀ᶠ k in atTop, C.μ k (C.χ k / S * w) ∘ₗ q k = C.μ k (C.χ k / (S * G) * w₂))

theorem topGerm_zero : TopGerm C 0 :=
  ⟨1, one_ne_zero, fun S w _ => ⟨0, 0, Eventually.of_forall fun k => by simp,
    Eventually.of_forall fun k => by simp⟩⟩

theorem topGerm_one : TopGerm C 1 :=
  ⟨1, one_ne_zero, fun S w _ => ⟨w, w, Eventually.of_forall fun k => by simp,
    Eventually.of_forall fun k => by simp [Module.End.one_eq_id]⟩⟩

theorem topGerm_mFam (g : K[X]) : TopGerm C (C.mFam g) := by
  refine ⟨1, one_ne_zero, fun S w _ => ⟨g * w, g * w, Eventually.of_forall fun k => ?_,
    Eventually.of_forall fun k => ?_⟩⟩
  · rw [ChiData.mFam_apply, ChiData.m_toV, mul_one]; ring_nf
  · rw [ChiData.mFam_apply, ChiData.μ_comp_m, mul_one]; ring_nf

theorem topGerm_DFam (g : K[X]) : TopGerm C (DFam g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [DFam_zero]; exact topGerm_zero C
  refine ⟨g, hg, fun S w hS => ⟨w % S, w % S, ?_, ?_⟩⟩
  · filter_upwards [eventually_dvd C (mul_ne_zero hS hg)] with k hk
    have hk' : S ∣ C.χ k := (dvd_mul_right S g).trans hk
    rw [DFam_apply, toV_div_mul_mod C hk', C.D_toV_of_degree_lt _
      (degree_χ_div_mul_lt C hk' (degree_mod_lt _ hS)), div_eq_div_mul_mul hk hS hg,
      show C.χ k / (S * g) * g * (w % S) = g * (C.χ k / (S * g) * (w % S)) by ring,
      mul_div_cancel_left₀ _ hg]
  · filter_upwards [eventually_dvd C (mul_ne_zero hS hg)] with k hk
    have hk' : S ∣ C.χ k := (dvd_mul_right S g).trans hk
    rw [DFam_apply, μ_div_mul_mod C hk', C.μ_comp_D
      (degree_χ_div_mul_lt C hk' (degree_mod_lt _ hS)), div_eq_div_mul_mul hk hS hg,
      show C.χ k / (S * g) * g * (w % S) = g * (C.χ k / (S * g) * (w % S)) by ring,
      mul_div_cancel_left₀ _ hg]

theorem TopGerm.add {a b : B K} (ha : TopGerm C a) (hb : TopGerm C b) : TopGerm C (a + b) := by
  obtain ⟨G₁, hG₁, h₁⟩ := ha
  obtain ⟨G₂, hG₂, h₂⟩ := hb
  refine ⟨G₁ * G₂, mul_ne_zero hG₁ hG₂, fun S w hS => ?_⟩
  obtain ⟨u₁, v₁, hu₁, hv₁⟩ := h₁ S w hS
  obtain ⟨u₂, v₂, hu₂, hv₂⟩ := h₂ S w hS
  have hD := eventually_dvd C (mul_ne_zero hS (mul_ne_zero hG₁ hG₂))
  have e₁ : ∀ k, S * (G₁ * G₂) ∣ C.χ k → C.χ k / (S * G₁) = C.χ k / (S * (G₁ * G₂)) * G₂ :=
    fun k hk => div_eq_div_mul_mul (by rwa [mul_assoc]) (mul_ne_zero hS hG₁) hG₂ |>.trans
      (by rw [mul_assoc])
  have e₂ : ∀ k, S * (G₁ * G₂) ∣ C.χ k → C.χ k / (S * G₂) = C.χ k / (S * (G₁ * G₂)) * G₁ :=
    fun k hk => div_eq_div_mul_mul (by rwa [mul_assoc, mul_comm G₂]) (mul_ne_zero hS hG₂) hG₁ |>.trans
      (by rw [mul_assoc, mul_comm G₂])
  refine ⟨u₁ * G₂ + u₂ * G₁, v₁ * G₂ + v₂ * G₁, ?_, ?_⟩
  · filter_upwards [hu₁, hu₂, hD] with k hk₁ hk₂ hk
    rw [Pi.add_apply, LinearMap.add_apply, hk₁, hk₂, ← map_add, e₁ k hk, e₂ k hk]; ring_nf
  · filter_upwards [hv₁, hv₂, hD] with k hk₁ hk₂ hk
    rw [Pi.add_apply, LinearMap.comp_add, hk₁, hk₂, ← C.μ_add, e₁ k hk, e₂ k hk]; ring_nf

theorem TopGerm.neg {a : B K} (ha : TopGerm C a) : TopGerm C (-a) := by
  obtain ⟨G, hG, h⟩ := ha
  refine ⟨G, hG, fun S w hS => ?_⟩
  obtain ⟨u, v, hu, hv⟩ := h S w hS
  refine ⟨-u, -v, hu.mono fun k hk => ?_, hv.mono fun k hk => ?_⟩
  · rw [Pi.neg_apply, LinearMap.neg_apply, hk, mul_neg, map_neg]
  · rw [Pi.neg_apply, LinearMap.comp_neg, hk, mul_neg, DartLean.BiToeplitz.ChiData.μ_neg]

theorem TopGerm.mul {a b : B K} (ha : TopGerm C a) (hb : TopGerm C b) : TopGerm C (a * b) := by
  obtain ⟨G₁, hG₁, h₁⟩ := ha
  obtain ⟨G₂, hG₂, h₂⟩ := hb
  refine ⟨G₂ * G₁, mul_ne_zero hG₂ hG₁, fun S w hS => ?_⟩
  obtain ⟨u₂, -, hu₂, -⟩ := h₂ S w hS
  obtain ⟨u, -, hu, -⟩ := h₁ (S * G₂) u₂ (mul_ne_zero hS hG₂)
  obtain ⟨-, v₁, -, hv₁⟩ := h₁ S w hS
  obtain ⟨-, v, -, hv⟩ := h₂ (S * G₁) v₁ (mul_ne_zero hS hG₁)
  refine ⟨u, v, ?_, ?_⟩
  · filter_upwards [hu₂, hu] with k hk₂ hk
    rw [Pi.mul_apply, mul_apply_eq_comp, hk₂, hk, mul_assoc]
  · filter_upwards [hv₁, hv] with k hk₁ hk
    rw [Pi.mul_apply, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hk₁, hk,
      show S * G₁ * G₂ = S * (G₂ * G₁) by ring]

theorem TopGerm.of_eventually_eq {a b : B K} (ha : TopGerm C a)
    (he : ∀ᶠ k in atTop, a k = b k) : TopGerm C b := by
  obtain ⟨G, hG, h⟩ := ha
  refine ⟨G, hG, fun S w hS => ?_⟩
  obtain ⟨u, v, hu, hv⟩ := h S w hS
  exact ⟨u, v, (hu.and he).mono fun k hk => by rw [← hk.2]; exact hk.1,
    (hv.and he).mono fun k hk => by rw [← hk.2]; exact hk.1⟩

theorem topGerm_of_mem_A {a : B K} (ha : a ∈ C.A) : TopGerm C a :=
  C.A_induction (topGerm_mFam C) (topGerm_DFam C) (topGerm_zero C) (topGerm_one C)
    (fun _ _ => TopGerm.add C) (fun _ => TopGerm.neg C) (fun _ _ => TopGerm.mul C) ha

theorem topGerm_of_mem_Q {q : B K} (hq : q ∈ C.Q) : TopGerm C q := by
  obtain ⟨a, ha, z, hz, rfl⟩ := C.mem_Q_iff_exists_add.1 hq
  exact (topGerm_of_mem_A C ha).of_eventually_eq C
    ((mem_finSupp.1 hz).mono fun k hk => by rw [Pi.add_apply, hk, add_zero])

end Chi

end RegQ

end BiToeplitz

end DartLean
