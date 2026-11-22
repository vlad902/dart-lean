module

public import DartLean.Slop.Rings.R_138.Def
public import Mathlib.RingTheory.Noetherian.OfPrime
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000138` is Noetherian (Nishimura, Theorem 1.4, first half)

Jun-ichi Nishimura, *A few examples of local rings, I*, Kyoto J. Math. **52** (2012) 51–87,
proof of Theorem 1.4, pp. 60–61:

> "With the notation above, we first show that `A` is Noetherian.  By a theorem of Cohen
> (cf. [21, (3.4)]), it is enough to see that every nonzero prime ideal `p` of `A` is finitely
> generated.  Take a nonzero prime ideal `p` of `A`.  Then `p ∩ R ≠ (0)`, because `R` and `A`
> have the same field of fractions.  Thus there exists `ℓ ∈ ℕ` such that `p_ℓ ∈ p ∩ P`.  Then
> `α_{jk} ∈ R + p_ℓ A` for every `j = 1,…,r` and every `k = 1,2,…` by (1.2.2).  Hence we have a
> canonical surjection `ι : R → A/p_ℓ A`, and `A/p_ℓ A` is essentially of finite type over `K`.
> Consequently `p` is finitely generated."

The formalization follows that outline exactly:

* §1 `R = S_N` is Noetherian.  This is the "essentially of finite type over `K`" step: `R` is a
  localization of `K[z₁,z₂,z₃]` (`K = Frac ℚ[{a_{ik}}]`), which is Noetherian by Hilbert's basis
  theorem.  We get it from a *surjection* `(K[z₁,z₂,z₃])_W ↠ R`, which avoids having to identify
  `R` with that localization on the nose.
* §2 `B = R + p_ℓ B` for every `ℓ` — the `α_k ∈ R + p_ℓ B` step, by Nishimura's (1.2.2)
  `α_k = c_k(α_{k+1} − t_k)` with `c_k = q_k p_{k+1}^{k+2}` (`alpha_138_chain`): once
  `ℓ ≤ k + 1` the factor `c_k` is divisible by `p_ℓ`, and the finitely many smaller `k` are
  handled by descending induction along the same relation.
* §3 `R ↠ A/p_ℓ A`, hence `A/p_ℓ A` is Noetherian.
* §4 Cohen's criterion (`IsNoetherianRing.of_prime_ne_bot`): a nonzero prime `p` of `A`
  contracts to a nonzero element of `S`, which must lie in `N ∖ {0} = P`, hence is some `p_ℓ`;
  then `p ⊇ p_ℓ A` is finitely generated because `A/p_ℓ A` is Noetherian and `p_ℓ A` is
  principal. -/

/-! ### §1  `R = S_N` is Noetherian -/

/-- `ℚ[{a_{ik}}]`, the coefficient ring. -/
abbrev D_138 : Type := MvPolynomial (Fin 3 × ℕ) ℚ

/-- `K = Frac ℚ[{a_{ik}}]`, Nishimura's base field. -/
abbrev K_138 : Type := FractionRing D_138

/-- `K[z₁,z₂,z₃]`. -/
abbrev C0_138 : Type := MvPolynomial (Fin 3) K_138

/-- A field is Noetherian. -/
instance K_138_isNoetherianRing : IsNoetherianRing K_138 :=
  (isNoetherianRing_iff_ideal_fg K_138).2 fun I =>
    (Ideal.eq_bot_or_top I).elim (fun h => h ▸ Submodule.fg_bot) fun h => ⟨{1}, by simp [h]⟩

instance Rsub_138_isLocalization : IsLocalization N_138.primeCompl Rsub_138 :=
  Localization.subalgebra.isLocalization_ofField L_138 N_138.primeCompl primeCompl_le_138

theorem evalZ_sectZ_138 (y : D_138) : evalZ_138 (sectZ_138 y) = y := by
  have : evalZ_138.comp sectZ_138 = AlgHom.id ℚ D_138 :=
    MvPolynomial.algHom_ext fun ij => by simp [sectZ_138]
  exact congrArg (fun f : D_138 →ₐ[ℚ] D_138 => f y) this

theorem sectZ_notMem_N_138 {y : D_138} (hy : y ≠ 0) : sectZ_138 y ∈ N_138.primeCompl := by
  intro hmem
  exact hy (by simpa [N_138, RingHom.mem_ker, evalZ_sectZ_138] using hmem)

/-- `ℚ[{a_{ik}}] → R`. -/
noncomputable def gD_138 : D_138 →+* Rsub_138 :=
  (algebraMap S_138 Rsub_138).comp (sectZ_138 : D_138 →ₐ[ℚ] S_138).toRingHom

theorem gD_138_isUnit (y : nonZeroDivisors D_138) : IsUnit (gD_138 y) :=
  IsLocalization.map_units Rsub_138
    ⟨sectZ_138 y, sectZ_notMem_N_138 (mem_nonZeroDivisors_iff_ne_zero.1 y.property)⟩

/-- `K → R`: every nonzero `a`-polynomial is invertible in `R = S_N`. -/
noncomputable def KtoR_138 : K_138 →+* Rsub_138 := IsLocalization.lift gD_138_isUnit

/-- `S = ℚ[{a_{ik}}][z] → K[z]`. -/
noncomputable def psiC_138 : S_138 →+* C0_138 :=
  eval₂Hom ((C : K_138 →+* C0_138).comp ((algebraMap D_138 K_138).comp (C : ℚ →+* D_138)))
    (Sum.elim (fun ij => C (algebraMap D_138 K_138 (X ij))) fun i => X i)

/-- `K[z] → R`. -/
noncomputable def phiC_138 : C0_138 →+* Rsub_138 :=
  eval₂Hom KtoR_138 fun i => algebraMap S_138 Rsub_138 (za_138 i)

theorem phiC_psiC_138 (s : S_138) : phiC_138 (psiC_138 s) = algebraMap S_138 Rsub_138 s := by
  have h : phiC_138.comp psiC_138 = (algebraMap S_138 Rsub_138 : S_138 →+* Rsub_138) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [psiC_138, phiC_138, KtoR_138, gD_138, sectZ_138]
    · match v with
      | Sum.inl ij => simp [psiC_138, phiC_138, KtoR_138, gD_138, sectZ_138]
      | Sum.inr i => simp [psiC_138, phiC_138, KtoR_138, gD_138, sectZ_138, za_138]
  exact congrArg (fun f : S_138 →+* Rsub_138 => f s) h

/-- `W = ψ(S ∖ N) ⊆ K[z]`. -/
noncomputable def WC_138 : Submonoid C0_138 := Submonoid.map psiC_138 N_138.primeCompl

theorem psiC_mem_WC_138 {s : S_138} (hs : s ∈ N_138.primeCompl) : psiC_138 s ∈ WC_138 :=
  Submonoid.mem_map_of_mem _ hs

/-- `K[z]_W`, a localization of the Noetherian ring `K[z₁,z₂,z₃]`. -/
abbrev CC_138 : Type := Localization WC_138

theorem phiC_138_isUnit (w : WC_138) : IsUnit (phiC_138 w) := by
  obtain ⟨s, hs, hsw⟩ := w.property
  rw [← hsw, phiC_psiC_138]
  exact IsLocalization.map_units Rsub_138 ⟨s, hs⟩

/-- `K[z]_W ↠ R`. -/
noncomputable def liftCC_138 : CC_138 →+* Rsub_138 := IsLocalization.lift phiC_138_isUnit

theorem liftCC_138_surjective : Function.Surjective liftCC_138 := by
  intro x
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq N_138.primeCompl x
  refine ⟨IsLocalization.mk' CC_138 (psiC_138 a) ⟨psiC_138 s, psiC_mem_WC_138 s.property⟩, ?_⟩
  rw [liftCC_138, IsLocalization.lift_mk'_spec]
  rw [phiC_psiC_138, phiC_psiC_138]
  exact (IsLocalization.mk'_spec' Rsub_138 a s).symm

/-- **`R = S_N` is Noetherian**: it is essentially of finite type over `K = Frac ℚ[{a_{ik}}]`,
being a localization of `K[z₁,z₂,z₃]`. -/
instance Rsub_138_isNoetherianRing : IsNoetherianRing Rsub_138 :=
  isNoetherianRing_of_surjective CC_138 Rsub_138 liftCC_138 liftCC_138_surjective

/-! ### §2  `B = R + p_ℓ B` -/

/-- An ideal of `B`, viewed as a subset of `Q(R)` (compare `Mset_138`). -/
def Iset_138 (I : Ideal Bsub_138) : Set L_138 :=
  {y | ∃ h : y ∈ Bsub_138, (⟨y, h⟩ : Bsub_138) ∈ I}

theorem Iset_zero_138 (I : Ideal Bsub_138) : (0 : L_138) ∈ Iset_138 I :=
  ⟨Bsub_138.zero_mem, I.zero_mem⟩

theorem Iset_add_138 {I : Ideal Bsub_138} {x y : L_138} (hx : x ∈ Iset_138 I)
    (hy : y ∈ Iset_138 I) : x + y ∈ Iset_138 I :=
  ⟨Bsub_138.add_mem hx.1 hy.1, Ideal.add_mem _ hx.2 hy.2⟩

theorem Iset_neg_138 {I : Ideal Bsub_138} {x : L_138} (hx : x ∈ Iset_138 I) : -x ∈ Iset_138 I :=
  ⟨Bsub_138.neg_mem hx.1, neg_mem hx.2⟩

theorem Iset_mul_right_138 {I : Ideal Bsub_138} {x y : L_138} (hx : x ∈ Iset_138 I)
    (hy : y ∈ Bsub_138) : x * y ∈ Iset_138 I :=
  ⟨Bsub_138.mul_mem hx.1 hy, Ideal.mul_mem_right (⟨y, hy⟩ : Bsub_138) _ hx.2⟩

theorem Iset_mul_left_138 {I : Ideal Bsub_138} {x y : L_138} (hx : x ∈ Bsub_138)
    (hy : y ∈ Iset_138 I) : x * y ∈ Iset_138 I :=
  ⟨Bsub_138.mul_mem hx hy.1, Ideal.mul_mem_left _ (⟨x, hx⟩ : Bsub_138) hy.2⟩

theorem mem_Iset_of_toB_138 {I : Ideal Bsub_138} {c : S_138} (h : toB_138 c ∈ I) :
    algebraMap S_138 L_138 c ∈ Iset_138 I :=
  ⟨algebraMap_mem_Bsub_138 c, h⟩

/-- `p_ℓ B`, an ideal of `B`. -/
noncomputable def Jid_138 (l : ℕ) : Ideal Bsub_138 := Ideal.span {toB_138 (p_138 l)}

theorem toB_p_mem_Jid_138 (l : ℕ) : toB_138 (p_138 l) ∈ Jid_138 l :=
  Ideal.subset_span rfl

theorem mem_Jset_of_dvd_138 {l : ℕ} {c : S_138} (h : p_138 l ∣ c) :
    algebraMap S_138 L_138 c ∈ Iset_138 (Jid_138 l) := by
  obtain ⟨d, rfl⟩ := h
  refine mem_Iset_of_toB_138 ?_
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (toB_p_mem_Jid_138 l)

theorem Jid_le_M_138 (l : ℕ) : Jid_138 l ≤ M_138 :=
  Ideal.span_le.2 (by rintro _ rfl; exact mem_M_of_mem_N_138 (p_138_mem_N l))

/-- `alpha_138_chain` with the explicit constant `c_k = q_k p_{k+1}^{k+2}` of Nishimura (1.2.2)
(the proof is the one of `alpha_138_chain`, which hides `c_k` behind an existential). -/
theorem alpha_chain_explicit_138 (k : ℕ) : ∃ t : S_138,
    alpha_138 k = algebraMap S_138 L_138 (q_138 k * p_138 (k + 1) ^ (k + 2)) *
      (alpha_138 (k + 1) - algebraMap S_138 L_138 t) := by
  obtain ⟨t, ht⟩ := G_138_succ_succ k
  refine ⟨t, ?_⟩
  have hq : algebraMap S_138 L_138 (q_138 k) ≠ 0 := algebraMap_q_138_ne_zero k
  have hp : algebraMap S_138 L_138 (p_138 (k + 1)) ≠ 0 := algebraMap_p_138_ne_zero (k + 1)
  have hG1 : F_138 (zz_138 0 (k + 1)) (zz_138 1 (k + 1)) = G_138 (k + 1) := rfl
  have hG2 : F_138 (zz_138 0 (k + 1 + 1)) (zz_138 1 (k + 1 + 1)) = G_138 (k + 2) := rfl
  rw [alpha_138, alpha_138, hG1, hG2, ht, q_138_succ]
  simp only [map_mul, map_add, map_pow, mul_pow]
  field_simp
  ring

/-- **Nishimura (1.2.2)**, the divisibility that makes the argument work: once `ℓ ≤ k + 1` the
factor `c_k = q_k p_{k+1}^{k+2}` of `α_k = c_k(α_{k+1} − t_k)` is divisible by `p_ℓ`, so
`α_k ∈ p_ℓ B`. -/
theorem alpha_mem_Jset_138 {l k : ℕ} (h : l ≤ k + 1) :
    alpha_138 k ∈ Iset_138 (Jid_138 l) := by
  obtain ⟨t, hct⟩ := alpha_chain_explicit_138 k
  have hdvd : p_138 l ∣ q_138 k * p_138 (k + 1) ^ (k + 2) := by
    rcases Nat.lt_or_ge k l with hk | hk
    · have hl : l = k + 1 := by omega
      exact hl ▸ (dvd_pow_self _ (Nat.succ_ne_zero _)).mul_left _
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))).mul_right _
  rw [hct]
  exact Iset_mul_right_138 (mem_Jset_of_dvd_138 hdvd)
    (Subring.sub_mem _ (alpha_mem_Bsub_138 (k + 1)) (algebraMap_mem_Bsub_138 t))

/-- Every `α_k` is congruent to an element of `R` modulo `p_ℓ B`: descending induction along
`α_k = c_k(α_{k+1} − t_k)`, started at `k = ℓ - 1` where `alpha_mem_Jset_138` applies. -/
theorem exists_rsub_alpha_138 (l : ℕ) :
    ∀ (d k : ℕ), l ≤ k + d + 1 → ∃ r ∈ Rsub_138, alpha_138 k - r ∈ Iset_138 (Jid_138 l)
  | 0, k, h => ⟨0, Rsub_138.zero_mem, by simpa using alpha_mem_Jset_138 (by omega)⟩
  | (d + 1), k, h => by
      by_cases hk : l ≤ k + 1
      · exact ⟨0, Rsub_138.zero_mem, by simpa using alpha_mem_Jset_138 hk⟩
      · obtain ⟨r, hr, hmem⟩ := exists_rsub_alpha_138 l d (k + 1) (by omega)
        obtain ⟨t, hct⟩ := alpha_chain_explicit_138 k
        set c : S_138 := q_138 k * p_138 (k + 1) ^ (k + 2) with hc
        refine ⟨algebraMap S_138 L_138 c * (r - algebraMap S_138 L_138 t),
          Rsub_138.mul_mem (Rsub_138.algebraMap_mem c)
            (Subalgebra.sub_mem _ hr (Rsub_138.algebraMap_mem t)), ?_⟩
        have he : alpha_138 k - algebraMap S_138 L_138 c * (r - algebraMap S_138 L_138 t)
            = algebraMap S_138 L_138 c * (alpha_138 (k + 1) - r) := by rw [hct]; ring
        rw [he]
        exact Iset_mul_left_138 (algebraMap_mem_Bsub_138 c) hmem

/-- **`B = R + p_ℓ B`**: every element of `B` is congruent modulo `p_ℓ B` to an element of `R`
(Nishimura's "`α_{jk} ∈ R + p_ℓ A` for every `j` and `k`, by (1.2.2)"). -/
theorem exists_rsub_mod_Jset_138 (l : ℕ) {x : L_138} (hx : x ∈ Bsub_138) :
    ∃ r ∈ Rsub_138, x - r ∈ Iset_138 (Jid_138 l) := by
  induction hx using Subring.closure_induction with
  | mem y hy =>
      rcases hy with hy | ⟨j, rfl⟩
      · exact ⟨y, hy, by simpa using Iset_zero_138 _⟩
      · exact exists_rsub_alpha_138 l l j (by omega)
  | zero => exact ⟨0, Rsub_138.zero_mem, by simpa using Iset_zero_138 _⟩
  | one => exact ⟨1, Rsub_138.one_mem, by simpa using Iset_zero_138 _⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨r, hr, h1⟩ := ihx
      obtain ⟨r', hr', h2⟩ := ihy
      refine ⟨r + r', Rsub_138.add_mem hr hr', ?_⟩
      have he : x + y - (r + r') = (x - r) + (y - r') := by ring
      rw [he]; exact Iset_add_138 h1 h2
  | neg x _ ih =>
      obtain ⟨r, hr, h1⟩ := ih
      refine ⟨-r, Rsub_138.neg_mem hr, ?_⟩
      have he : -x - -r = -(x - r) := by ring
      rw [he]; exact Iset_neg_138 h1
  | mul x y _ hy ihx ihy =>
      obtain ⟨r, hr, h1⟩ := ihx
      obtain ⟨r', hr', h2⟩ := ihy
      refine ⟨r * r', Rsub_138.mul_mem hr hr', ?_⟩
      have he : x * y - r * r' = (x - r) * y + r * (y - r') := by ring
      rw [he]
      exact Iset_add_138 (Iset_mul_right_138 h1 hy)
        (Iset_mul_left_138 (Rsub_le_Bsub_138 hr) h2)

/-! ### §3  `R ↠ A/p_ℓ A` -/

/-- `R ⊆ B`. -/
noncomputable def RtoB_138 : Rsub_138 →+* Bsub_138 where
  toFun r := ⟨(r : L_138), Rsub_le_Bsub_138 r.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem RtoB_coe_138 (r : Rsub_138) : (RtoB_138 r : L_138) = (r : L_138) := rfl

@[simp] theorem RtoB_algebraMap_138 (a : S_138) :
    RtoB_138 (algebraMap S_138 Rsub_138 a) = toB_138 a := by
  refine Subtype.ext ?_
  rw [RtoB_coe_138]
  rfl

theorem exists_rsub_mod_Jid_138 (l : ℕ) (b : Bsub_138) :
    ∃ r : Rsub_138, b - RtoB_138 r ∈ Jid_138 l := by
  obtain ⟨r, hr, h1, h2⟩ := exists_rsub_mod_Jset_138 l b.property
  refine ⟨⟨r, hr⟩, ?_⟩
  exact (Subtype.ext rfl : (⟨(b : L_138) - r, h1⟩ : Bsub_138) = b - RtoB_138 ⟨r, hr⟩) ▸ h2

/-- An element of `R` that is not in `M` is a unit of `R`: `R` is local with maximal ideal
`NR`, and `M ∩ R = NR`. -/
theorem isUnit_of_RtoB_notMem_M_138 {r : Rsub_138} (h : RtoB_138 r ∉ M_138) : IsUnit r := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq N_138.primeCompl r
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hcon
  refine h ?_
  have hu : IsUnit (RtoB_138 (algebraMap S_138 Rsub_138 s)) :=
    (IsLocalization.map_units Rsub_138 s).map RtoB_138
  have heq : RtoB_138 (IsLocalization.mk' Rsub_138 a s) *
      RtoB_138 (algebraMap S_138 Rsub_138 s) = toB_138 a := by
    rw [← map_mul, IsLocalization.mk'_spec, RtoB_algebraMap_138]
  refine (Ideal.mul_unit_mem_iff_mem _ hu).1 ?_
  rw [heq]
  exact mem_M_of_mem_N_138 hcon

noncomputable instance R_138_algebra : Algebra Bsub_138 R_138 :=
  inferInstanceAs (Algebra Bsub_138 (Localization.AtPrime M_138))

instance R_138_isLocalization : IsLocalization M_138.primeCompl R_138 :=
  inferInstanceAs (IsLocalization M_138.primeCompl (Localization.AtPrime M_138))

/-- `R → A`. -/
noncomputable def RtoA_138 : Rsub_138 →+* R_138 := (algebraMap Bsub_138 R_138).comp RtoB_138

/-- `p_ℓ A`, an ideal of `A = R_138`. -/
noncomputable def IA_138 (l : ℕ) : Ideal R_138 := (Jid_138 l).map (algebraMap Bsub_138 R_138)

theorem mem_IA_of_mem_Jid_138 {l : ℕ} {b : Bsub_138} (h : b ∈ Jid_138 l) :
    algebraMap Bsub_138 R_138 b ∈ IA_138 l := Ideal.mem_map_of_mem _ h

theorem IA_138_fg (l : ℕ) : (IA_138 l).FG :=
  Ideal.FG.map (Submodule.fg_span_singleton _) _

/-- **`R ↠ A/p_ℓ A`** (Nishimura's "canonical surjection `ι : R → A/p_ℓ A`"): `B = R + p_ℓ B`
by `exists_rsub_mod_Jid_138`, and every `u ∈ B ∖ M` is congruent modulo `p_ℓ B` to a *unit* of
`R`, so inverting `B ∖ M` adds nothing modulo `p_ℓ A`. -/
theorem quotient_RtoA_surjective_138 (l : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (IA_138 l)).comp RtoA_138) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b, u, rfl⟩ := IsLocalization.exists_mk'_eq M_138.primeCompl x
  obtain ⟨r, hr⟩ := exists_rsub_mod_Jid_138 l b
  obtain ⟨v, hv⟩ := exists_rsub_mod_Jid_138 l (u : Bsub_138)
  have hvM : RtoB_138 v ∉ M_138 := by
    intro hmem
    refine u.property ?_
    have hu : (u : Bsub_138) = ((u : Bsub_138) - RtoB_138 v) + RtoB_138 v := by ring
    rw [hu]
    exact Ideal.add_mem _ (Jid_le_M_138 l hv) hmem
  obtain ⟨w, hw⟩ := (isUnit_of_RtoB_notMem_M_138 hvM).exists_right_inv
  refine ⟨r * w, ?_⟩
  have hnu : IsUnit (algebraMap Bsub_138 R_138 (u : Bsub_138)) :=
    IsLocalization.map_units R_138 u
  have hxnu : IsLocalization.mk' R_138 b u * algebraMap Bsub_138 R_138 (u : Bsub_138) =
      algebraMap Bsub_138 R_138 b := IsLocalization.mk'_spec R_138 b u
  have hsw : RtoA_138 v * RtoA_138 w = 1 := by rw [← map_mul, hw, map_one]
  have h1 : algebraMap Bsub_138 R_138 b - RtoA_138 r ∈ IA_138 l := by
    have := mem_IA_of_mem_Jid_138 hr
    rwa [map_sub] at this
  have h2 : algebraMap Bsub_138 R_138 (u : Bsub_138) - RtoA_138 v ∈ IA_138 l := by
    have := mem_IA_of_mem_Jid_138 hv
    rwa [map_sub] at this
  refine Ideal.Quotient.eq.2 ?_
  refine (Ideal.mul_unit_mem_iff_mem _ hnu).1 ?_
  have key : (RtoA_138 (r * w) - IsLocalization.mk' R_138 b u) *
      algebraMap Bsub_138 R_138 (u : Bsub_138) =
      RtoA_138 r * RtoA_138 w *
        (algebraMap Bsub_138 R_138 (u : Bsub_138) - RtoA_138 v) -
      (algebraMap Bsub_138 R_138 b - RtoA_138 r) := by
    rw [map_mul]
    linear_combination (-1 : R_138) * hxnu + RtoA_138 r * hsw
  rw [key]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) h1

instance quotient_IA_138_isNoetherianRing (l : ℕ) : IsNoetherianRing (R_138 ⧸ IA_138 l) :=
  isNoetherianRing_of_surjective Rsub_138 _ _ (quotient_RtoA_surjective_138 l)

/-! ### §4  Cohen's criterion -/

@[simp] theorem RtoA_algebraMap_138 (a : S_138) :
    RtoA_138 (algebraMap S_138 Rsub_138 a) = algebraMap Bsub_138 R_138 (toB_138 a) :=
  congrArg (algebraMap Bsub_138 R_138) (RtoB_algebraMap_138 a)

/-- A nonzero prime of `A` meets `S ∖ {0}` inside `N`, hence contains one of Heitmann's `p_ℓ`:
`R` and `A` have the same field of fractions, and an element of `S ∖ N` is a unit of `R ⊆ A`. -/
theorem exists_p_mem_of_prime_138 {p : Ideal R_138} (hp : p.IsPrime) (hne : p ≠ ⊥) :
    ∃ l : ℕ, algebraMap Bsub_138 R_138 (toB_138 (p_138 l)) ∈ p := by
  obtain ⟨x, hxp, hx0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  obtain ⟨b, u, rfl⟩ := IsLocalization.exists_mk'_eq M_138.primeCompl x
  have hbp : algebraMap Bsub_138 R_138 b ∈ p := by
    rw [← IsLocalization.mk'_spec R_138 b u]
    exact Ideal.mul_mem_right _ _ hxp
  have hb0 : (b : L_138) ≠ 0 := by
    intro h
    exact hx0 (by rw [show b = 0 from Subtype.ext h, IsLocalization.mk'_zero])
  obtain ⟨a, s, hbas⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors S_138) (b : L_138)
  have hkey : toB_138 a = b * toB_138 s := by
    refine Subtype.ext ?_
    change algebraMap S_138 L_138 a = (b : L_138) * algebraMap S_138 L_138 s
    rw [← hbas]
    exact (IsLocalization.mk'_spec L_138 a s).symm
  have hap : algebraMap Bsub_138 R_138 (toB_138 a) ∈ p := by
    rw [hkey, map_mul]
    exact Ideal.mul_mem_right _ _ hbp
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hb0 (by simp [← hbas])
  have haN : a ∈ N_138 := by
    by_contra hcon
    refine hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hap ?_)
    have : IsUnit (RtoA_138 (algebraMap S_138 Rsub_138 a)) :=
      (IsLocalization.map_units Rsub_138 (⟨a, hcon⟩ : N_138.primeCompl)).map RtoA_138
    rwa [RtoA_algebraMap_138] at this
  obtain ⟨l, hl⟩ := p_138_surjective a ⟨haN, ha0⟩
  exact ⟨l, by rw [hl]; exact hap⟩

/-- **`RING_000138` is Noetherian** (Nishimura, Theorem 1.4).

By Cohen's criterion it suffices that every nonzero prime `p` of `A` is finitely generated.
Such a `p` contains some `p_ℓ` (`exists_p_mem_of_prime_138`), `A/p_ℓ A` is Noetherian because
`R ↠ A/p_ℓ A` (`quotient_RtoA_surjective_138`) and `R` is Noetherian
(`Rsub_138_isNoetherianRing`), and `p_ℓ A` is principal; so `p` is finitely generated. -/
instance R_138_isNoetherianRing : IsNoetherianRing R_138 := by
  refine IsNoetherianRing.of_prime_ne_bot fun p hp hne => ?_
  obtain ⟨l, hl⟩ := exists_p_mem_of_prime_138 hp hne
  have hle : IA_138 l ≤ p :=
    Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (by rintro _ rfl; exact hl))
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk (IA_138 l))
    (Ideal.fg_of_isNoetherianRing _) ?_ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.2 hle]
  exact IA_138_fg l

end DartLean
