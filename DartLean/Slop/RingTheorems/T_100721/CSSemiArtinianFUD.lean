module

public import DartLean.Slop.Socle.LoewyLength
public import Mathlib.RingTheory.Length
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # Left CS + left semi-Artinian ⟹ left finite uniform dimension

The engine of `T_100721`.  For a ring `R` that is left CS (`IsCSRing R`) and left
semi-Artinian (its left Loewy series reaches `⊤`), `R` has no infinite independent family of
nonzero left ideals (`CSSemiArtinian.P_85_left`).

**Invariant.**  For a direct summand `D` of `_RR` let `lev D` be the least ordinal `α` with
`D ≤ L_α` (`L` the left Loewy series of `R`).  `D` is cyclic, so `lev D = γ + 1` is a successor,
and `D` maps onto a finitely generated, hence finite-length, submodule of
`Soc(R ⧸ L_γ) = L_{γ+1} ⧸ L_γ`; let `top D` be its length (`Order.height` in the submodule
lattice of `R ⧸ L_γ`).  The pair `μ D = (lev D, top D)` lives in the well-ordered `Ordinal ×ₗ ℕ∞`.

**Descent.**  If `D = C ⊕ C₂` with `C, C₂ ≠ 0` summands of `R`, then `μ C < μ D` or `μ C₂ < μ D`
(`lt_or_lt_of_split`): `lev D = max (lev C) (lev C₂)`, and when both equal `γ + 1` the image of
`C` in `R ⧸ L_γ` is strictly smaller than that of `D` (else projecting onto `C₂`, a right
multiplication, which preserves every `L_α` (`mul_mem_loewySeries`), would put `C₂` into `L_γ`).

**Splitting** (`exists_split`).  If the summand `D` contains an independent family `Nₙ` of nonzero
left ideals, let `X = ⨆ N₂ₙ`, `Y = ⨆ N₂ₙ₊₁` and `C` maximal with `X ≤ C ≤ D`, `C ⊓ Y = 0` (Zorn).
Then `C` is closed in `R` (an essential extension projects into `D` along the complement of `D`),
so by CS it is a summand, and `D = C ⊕ C₂` with `C₂ = D ⊓ C'`.  `C` contains the `N₂ₙ`, and the
projection onto `C₂` is injective on `Y`, so `C₂` contains the images of the `N₂ₙ₊₁`.

A minimal counterexample for `μ` then cannot exist (the minimal-counterexample argument, made
concrete for summands of `_RR`).
-/

namespace CSSemiArtinian

variable {R : Type u} [Ring R]

/-! ### The level of a left ideal -/

/-- The least Loewy index whose term contains `D`. -/
noncomputable def lev (D : Ideal R) : Ordinal.{u} := sInf {α | D ≤ loewySeries R R α}

theorem le_loewySeries_lev (hsa : ∃ α, loewySeries R R α = ⊤) (D : Ideal R) :
    D ≤ loewySeries R R (lev D) := by
  obtain ⟨α, hα⟩ := hsa
  have hne : ({α | D ≤ loewySeries R R α} : Set Ordinal.{u}).Nonempty :=
    ⟨α, by simp only [Set.mem_ofPred_eq, hα, le_top]⟩
  exact csInf_mem hne

theorem lev_le {D : Ideal R} {α : Ordinal.{u}} (h : D ≤ loewySeries R R α) : lev D ≤ α :=
  csInf_le' h

theorem lev_mono (hsa : ∃ α, loewySeries R R α = ⊤) {C D : Ideal R} (h : C ≤ D) :
    lev C ≤ lev D :=
  lev_le (h.trans (le_loewySeries_lev hsa D))

/-- The level of a nonzero cyclic left ideal is a successor ordinal. -/
theorem exists_lev_eq_succ (hsa : ∃ α, loewySeries R R α = ⊤) {e : R} (he : e ≠ 0) :
    ∃ γ, lev (Ideal.span {e}) = Order.succ γ := by
  set D : Ideal R := Ideal.span {e}
  have hD := le_loewySeries_lev hsa D
  have heD : e ∈ loewySeries R R (lev D) := hD (Ideal.mem_span_singleton_self e)
  rcases Ordinal.zero_or_succ_or_isSuccLimit (lev D) with h0 | ⟨γ, hγ⟩ | hlim
  · rw [h0, loewySeries_zero, Submodule.mem_bot] at heD
    exact absurd heD he
  · exact ⟨γ, hγ.symm⟩
  · exfalso
    rw [loewySeries_limit hlim] at heD
    have : Nonempty (Set.Iio (lev D)) := ⟨⟨0, hlim.bot_lt⟩⟩
    have hdir : Directed (· ≤ ·) fun β : Set.Iio (lev D) => loewySeries R R β.val :=
      Monotone.directed_le fun β β' h => loewySeries_mono h
    obtain ⟨β, hβ⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp heD
    have : lev D ≤ β.val := lev_le ((Ideal.span_singleton_le_iff_mem _).mpr hβ)
    exact absurd β.property (not_lt.mpr this)

/-! ### The top of a left ideal -/

/-- The image of `D` in `R ⧸ L_γ`, `γ` the predecessor of `lev D`. -/
noncomputable def topImg (D : Ideal R) : Submodule R (R ⧸ loewySeries R R (Ordinal.pred (lev D))) :=
  Submodule.map (loewySeries R R (Ordinal.pred (lev D))).mkQ D

/-- The length of the top Loewy layer of `D`. -/
noncomputable def top (D : Ideal R) : ℕ∞ := Order.height (topImg D)

/-- The invariant `μ D = (lev D, top D)`. -/
noncomputable def μ (D : Ideal R) : Ordinal.{u} ×ₗ ℕ∞ := toLex (lev D, top D)

theorem top_lt_top (hsa : ∃ α, loewySeries R R α = ⊤) {e : R} {γ : Ordinal.{u}}
    (hγ : lev (Ideal.span {e}) = Order.succ γ) : top (Ideal.span {e}) < ⊤ := by
  set D : Ideal R := Ideal.span {e}
  have hpred : Ordinal.pred (lev D) = γ := by rw [hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
  have hD := le_loewySeries_lev hsa D
  rw [hγ, loewySeries_succ] at hD
  -- the image lies in the socle of `R ⧸ L_γ`
  have hle : Submodule.map (loewySeries R R γ).mkQ D ≤ TauCeti.socle R (R ⧸ loewySeries R R γ) :=
    Submodule.map_le_iff_le_comap.mpr hD
  have hss : IsSemisimpleModule R (Submodule.map (loewySeries R R γ).mkQ D) :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfg : (Submodule.map (loewySeries R R γ).mkQ D).FG :=
    (Submodule.fg_span_singleton e).map _
  have : Module.Finite R (Submodule.map (loewySeries R R γ).mkQ D) := Module.Finite.iff_fg.mpr hfg
  have : IsNoetherian R (Submodule.map (loewySeries R R γ).mkQ D) := inferInstance
  have : IsArtinian R (Submodule.map (loewySeries R R γ).mkQ D) := inferInstance
  have hlen := Module.length_ne_top (R := R) (M := Submodule.map (loewySeries R R γ).mkQ D)
  rw [Module.length_submodule] at hlen
  unfold top topImg
  rw [hpred]
  exact hlen.lt_top

/-! ### The descent step -/

/-- **Descent.**  If `D` splits as `C ⊕ C₂` with `C ≠ 0` a summand and `C₂` a summand whose
complement contains `C`, then one of the two pieces has a smaller invariant. -/
theorem lt_or_lt_of_split (hsa : ∃ α, loewySeries R R α = ⊤) {D C C₂ K : Ideal R}
    (hC : ∃ C' : Ideal R, IsCompl C C')
    (hsup : C ⊔ C₂ = D) (hC₂K : IsCompl C₂ K) (hCK : C ≤ K)
    (hC0 : C ≠ ⊥) : μ C < μ D ∨ μ C₂ < μ D := by
  obtain ⟨C', hCC'⟩ := hC
  obtain ⟨c, -, hcC⟩ := exists_isIdempotentElem_span_eq_of_isCompl hCC'
  have hlC : lev C ≤ lev D := lev_mono hsa (hsup ▸ le_sup_left)
  have hlC₂ : lev C₂ ≤ lev D := lev_mono hsa (hsup ▸ le_sup_right)
  rcases lt_or_eq_of_le hlC with hlt | heqC
  · exact Or.inl (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt))
  rcases lt_or_eq_of_le hlC₂ with hlt | heqC₂
  · exact Or.inr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt))
  left
  refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heqC, ?_⟩)
  -- both pieces sit at the level `γ + 1` of `D`
  have hc0 : c ≠ 0 := fun h => hC0 (by rw [hcC, h, Ideal.span_singleton_eq_bot.mpr rfl])
  obtain ⟨γ, hγ⟩ := exists_lev_eq_succ hsa hc0
  rw [← hcC] at hγ
  have hpred : ∀ E : Ideal R, lev E = Order.succ γ → Ordinal.pred (lev E) = γ := fun E hE => by
    rw [hE, Order.succ_eq_add_one, Ordinal.pred_add_one]
  have hγD : lev D = Order.succ γ := heqC ▸ hγ
  have hγC₂ : lev C₂ = Order.succ γ := heqC₂ ▸ hγD
  have htopC : top C = Order.height (Submodule.map (loewySeries R R γ).mkQ C) := by
    unfold top topImg; rw [hpred C hγ]
  have htopD : top D = Order.height (Submodule.map (loewySeries R R γ).mkQ D) := by
    unfold top topImg; rw [hpred D hγD]
  have hfin : top C < ⊤ := by
    have := hγ
    rw [hcC] at this ⊢
    exact top_lt_top hsa this
  rw [htopC, htopD]
  rw [htopC] at hfin
  refine Order.height_strictMono (lt_of_le_of_ne (Submodule.map_mono (hsup ▸ le_sup_left)) ?_) hfin
  intro hmapeq
  -- projecting onto `C₂` along `K` puts `C₂` inside `L_γ`
  obtain ⟨k, hk, g, hg, hkg⟩ := Submodule.mem_sup.mp (hC₂K.symm.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
  have hproj : ∀ x : R, x = x * k + x * g := fun x => by rw [← mul_add, hkg, mul_one]
  have hCg : ∀ y ∈ C, y * g = 0 := fun y hy => by
    have h1 : y * g ∈ C₂ := Ideal.mul_mem_left _ y hg
    have h2 : y * g ∈ K := by
      have : y * g = y - y * k := by rw [eq_sub_iff_add_eq, add_comm, ← hproj y]
      rw [this]
      exact sub_mem (hCK hy) (Ideal.mul_mem_left _ y hk)
    exact (Submodule.disjoint_def.mp hC₂K.disjoint) _ h1 h2
  have hC₂g : ∀ x ∈ C₂, x * g = x := fun x hx => by
    have h1 : x * k ∈ K := Ideal.mul_mem_left _ x hk
    have h2 : x * k ∈ C₂ := by
      have : x * k = x - x * g := by rw [eq_sub_iff_add_eq, ← hproj x]
      rw [this]
      exact sub_mem hx (Ideal.mul_mem_left _ x hg)
    have h0 := (Submodule.disjoint_def.mp hC₂K.disjoint) _ h2 h1
    have := hproj x
    rw [h0, zero_add] at this
    exact this.symm
  have hle : C₂ ≤ loewySeries R R γ := by
    intro x hx
    have hxD : x ∈ D := hsup ▸ Submodule.mem_sup_right hx
    have : (loewySeries R R γ).mkQ x ∈ Submodule.map (loewySeries R R γ).mkQ C :=
      hmapeq ▸ Submodule.mem_map_of_mem hxD
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp this
    have hdiff : x - y ∈ loewySeries R R γ := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      simp only [Submodule.mkQ_apply] at hyx
      rw [hyx, sub_self]
    have := mul_mem_loewySeries hdiff g
    rwa [sub_mul, hC₂g x hx, hCg y hy, sub_zero] at this
  have := lev_le hle
  rw [hγC₂] at this
  exact (Order.lt_succ γ).not_ge this

/-! ### The splitting step -/

/-- `E` contains an infinite independent family of nonzero left ideals. -/
def Bad (E : Ideal R) : Prop :=
  ∃ N : ℕ → Ideal R, (∀ n, N n ≠ ⊥) ∧ iSupIndep N ∧ ∀ n, N n ≤ E

theorem Bad.ne_bot {E : Ideal R} (h : Bad E) : E ≠ ⊥ := by
  obtain ⟨N, hN0, -, hNE⟩ := h
  exact fun hE => hN0 0 (le_bot_iff.mp (hE ▸ hNE 0))

/-- The image of an independent family under a map injective on its supremum is independent. -/
theorem iSupIndep_map {ι : Type*} {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] {N : ι → Submodule R M} (hind : iSupIndep N) (f : M →ₗ[R] M')
    (hf : ∀ y ∈ ⨆ i, N i, f y = 0 → y = 0) : iSupIndep fun i => (N i).map f := by
  intro i
  rw [Submodule.disjoint_def]
  intro z hz hz'
  have hsup : (⨆ (j : ι) (_ : j ≠ i), (N j).map f) = (⨆ (j : ι) (_ : j ≠ i), N j).map f := by
    simp only [Submodule.map_iSup]
  rw [hsup] at hz'
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp hz'
  have hamem : a ∈ ⨆ i, N i := Submodule.mem_iSup_of_mem i ha
  have hbmem : b ∈ ⨆ i, N i :=
    (iSup₂_le fun j _ => le_iSup N j : (⨆ (j : ι) (_ : j ≠ i), N j) ≤ ⨆ i, N i) hb
  have hba : b - a = 0 := hf _ (sub_mem hbmem hamem) (by rw [map_sub, hab, sub_self])
  rw [sub_eq_zero] at hba
  subst hba
  have : b = 0 := (Submodule.disjoint_def.mp (hind i)) b ha hb
  rw [this, map_zero]

/-- Decomposition along a complementary pair: with `1 = d + d'`, right multiplication by `d`
fixes `D` and kills `D'`. -/
theorem mul_eq_self_of_isCompl {D D' : Ideal R} (h : IsCompl D D') {d d' : R} (hd : d ∈ D)
    (hd' : d' ∈ D') (hdd : d + d' = 1) {x : R} (hx : x ∈ D) : x * d = x := by
  have h1 : x * d' ∈ D' := Ideal.mul_mem_left _ x hd'
  have h2 : x * d' ∈ D := by
    have : x * d' = x - x * d := by rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hdd, mul_one]
    rw [this]
    exact sub_mem hx (Ideal.mul_mem_left _ x hd)
  have h0 : x * d' = 0 := (Submodule.disjoint_def.mp h.disjoint) _ h2 h1
  calc x * d = x * d + x * d' := by rw [h0, add_zero]
    _ = x := by rw [← mul_add, hdd, mul_one]

/-- **Splitting.**  A bad summand of `_RR` is the sum of two bad summands, in the shape
`lt_or_lt_of_split` consumes. -/
theorem exists_split (hcs : IsCSRing R) {D D' : Ideal R} (hDD' : IsCompl D D') (hbad : Bad D) :
    ∃ C C₂ K : Ideal R, (∃ C' : Ideal R, IsCompl C C') ∧ C ⊔ C₂ = D ∧ IsCompl C₂ K ∧ C ≤ K ∧
      Bad C ∧ Bad C₂ := by
  classical
  obtain ⟨N, hN0, hind, hND⟩ := hbad
  set X : Ideal R := ⨆ i ∈ {n : ℕ | Even n}, N i with hX
  set Y : Ideal R := ⨆ i ∈ {n : ℕ | ¬ Even n}, N i with hY
  have hXY : Disjoint X Y := hind.disjoint_biSup_biSup (Set.disjoint_left.mpr fun _ h h' => h' h)
  have hXD : X ≤ D := iSup₂_le fun i _ => hND i
  have hYD : Y ≤ D := iSup₂_le fun i _ => hND i
  have hNX : ∀ n, N (2 * n) ≤ X := fun n =>
    le_biSup (fun i => N i) (show Even (2 * n) from even_two_mul n)
  have hNY : ∀ n, N (2 * n + 1) ≤ Y := fun n =>
    le_biSup (fun i => N i) (show ¬ Even (2 * n + 1) from Nat.not_even_two_mul_add_one n)
  -- Zorn: `C` maximal with `X ≤ C ≤ D` and `C ⊓ Y = 0`.
  obtain ⟨C, hXC, hmax⟩ :
      ∃ C, X ≤ C ∧ Maximal (· ∈ {K : Ideal R | K ≤ D ∧ Disjoint K Y}) C := by
    refine zorn_le_nonempty₀ _ (fun c hcsub hchain y hy => ?_) X ⟨hXD, hXY⟩
    refine ⟨sSup c, ⟨sSup_le fun K hK => (hcsub hK).1, ?_⟩, fun z hz => le_sSup hz⟩
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxS, hxY⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hcsub hJc).2.le_bot ⟨hxJ, hxY⟩
  have hCD : C ≤ D := hmax.1.1
  have hCY : Disjoint C Y := hmax.1.2
  -- projection onto `D` along `D'`
  obtain ⟨d, hd, d', hd', hdd⟩ :=
    Submodule.mem_sup.mp (hDD'.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
  have hmulD : ∀ x ∈ D, x * d = x := fun x hx => mul_eq_self_of_isCompl hDD' hd hd' hdd hx
  -- `C` is closed in `R`
  have hclosed : ∀ K' : Ideal R, IsEssentialIn C K' → K' = C := by
    intro K' hK'
    have hK'D' : Disjoint K' D' := by
      rw [disjoint_iff]
      by_contra hne
      refine hK'.2 (K' ⊓ D') inf_le_left hne (le_bot_iff.mp ?_)
      exact le_trans (le_inf (inf_le_left.trans hCD) (inf_le_right.trans inf_le_right))
        hDD'.disjoint.le_bot
    set P : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R d) K' with hP
    have hmemP : ∀ k ∈ K', k * d ∈ P := fun k hk => Submodule.mem_map_of_mem hk
    have hPD : P ≤ D := by
      rintro _ ⟨k, -, rfl⟩
      exact Ideal.mul_mem_left _ k hd
    have hCP : C ≤ P := fun c hc => by
      have := hmemP c (hK'.le hc)
      rwa [hmulD c (hCD hc)] at this
    -- elementwise essentiality of `C` in `P`
    have hessP : ∀ z ∈ P, z ≠ 0 → ∃ r : R, r * z ≠ 0 ∧ r * z ∈ C := by
      rintro _ ⟨k, hk, rfl⟩ hz
      have hk0 : k ≠ 0 := fun h => hz (by simp [h])
      obtain ⟨r, hr0, hrC⟩ := exists_smul_mem_of_isEssentialIn hK' hk hk0
      have hr0' : r * k ≠ 0 := hr0
      have hrC' : r * k ∈ C := hrC
      refine ⟨r, ?_, ?_⟩
      · change r * (k * d) ≠ 0
        rw [← mul_assoc, hmulD _ (hCD hrC')]
        exact hr0'
      · change r * (k * d) ∈ C
        rw [← mul_assoc, hmulD _ (hCD hrC')]
        exact hrC'
    have hPY : Disjoint P Y := by
      rw [Submodule.disjoint_def]
      intro z hzP hzY
      by_contra hz
      obtain ⟨r, hr0, hrC⟩ := hessP z hzP hz
      exact hr0 ((Submodule.disjoint_def.mp hCY) _ hrC (Ideal.mul_mem_left _ r hzY))
    have hPC : P = C := (hmax.eq_of_ge ⟨hPD, hPY⟩ hCP)
    refine le_antisymm (fun k hk => ?_) hK'.le
    have hkd : k * d ∈ C := hPC ▸ hmemP k hk
    have hkd' : k * d' = 0 := by
      have h1 : k * d' ∈ D' := Ideal.mul_mem_left _ k hd'
      have h2 : k * d' ∈ K' := by
        have : k * d' = k - k * d := by rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hdd, mul_one]
        rw [this]
        exact sub_mem hk (hK'.le hkd)
      exact (Submodule.disjoint_def.mp hK'D') _ h2 h1
    have : k = k * d := by
      calc k = k * d + k * d' := by rw [← mul_add, hdd, mul_one]
        _ = k * d := by rw [hkd', add_zero]
    rw [this]
    exact hkd
  -- so `C` is a summand of `R`
  have hC0 : C ≠ ⊥ := fun h => hN0 0 (le_bot_iff.mp (h ▸ (hNX 0).trans hXC))
  obtain ⟨E, ⟨E', hEE'⟩, hCE⟩ := hcs C
  have hEC : E = C := hclosed E hCE
  subst hEC
  set C₂ : Ideal R := E' ⊓ D with hC₂
  set K : Ideal R := E ⊔ D' with hK
  have hDK : D ⊓ K ≤ E := by
    rw [hK, inf_comm, sup_inf_assoc_of_le D' hCD, hDD'.symm.inf_eq_bot, sup_bot_eq]
  have hsup : E ⊔ C₂ = D := by
    rw [hC₂, ← sup_inf_assoc_of_le E' hCD, hEE'.sup_eq_top, top_inf_eq]
  have hcompl : IsCompl C₂ K := by
    constructor
    · rw [disjoint_iff, ← le_bot_iff]
      calc C₂ ⊓ K ≤ E' ⊓ E := le_inf (inf_le_left.trans inf_le_left)
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans hDK)
        _ = ⊥ := by rw [inf_comm, hEE'.inf_eq_bot]
    · rw [codisjoint_iff, hK, ← sup_assoc, sup_comm C₂ E, hsup, hDD'.sup_eq_top]
  refine ⟨E, C₂, K, ⟨E', hEE'⟩, hsup, hcompl, le_sup_left, ?_, ?_⟩
  · -- the even part
    refine ⟨fun n => N (2 * n), fun n => hN0 _,
      hind.comp (f := fun n => 2 * n) (fun a b h => by simp at h; omega),
      fun n => (hNX n).trans hXC⟩
  · -- the projected odd part
    obtain ⟨k, hk, g, hg, hkg⟩ :=
      Submodule.mem_sup.mp (hcompl.symm.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
    have hYinj : ∀ y ∈ Y, y * g = 0 → y = 0 := by
      intro y hy hyg
      have hyK : y ∈ K := by
        have : y = y * k := by
          calc y = y * k + y * g := by rw [← mul_add, hkg, mul_one]
            _ = y * k := by rw [hyg, add_zero]
        rw [this]
        exact Ideal.mul_mem_left _ y hk
      exact (Submodule.disjoint_def.mp hCY) y (hDK ⟨hYD hy, hyK⟩) hy
    set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R g
    refine ⟨fun n => Submodule.map f (N (2 * n + 1)), fun n => ?_, ?_, fun n => ?_⟩
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hN0 (2 * n + 1))
      refine fun hbot => hy0 (hYinj y (hNY n hy) ?_)
      change Submodule.map f (N (2 * n + 1)) = ⊥ at hbot
      have : f y ∈ Submodule.map f (N (2 * n + 1)) := Submodule.mem_map_of_mem hy
      rw [hbot, Submodule.mem_bot] at this
      exact this
    · refine iSupIndep_map (N := fun n => N (2 * n + 1))
        (hind.comp (f := fun n => 2 * n + 1) (fun a b h => by simp at h; omega)) f
        fun y hy hfy => hYinj y ?_ hfy
      exact (iSup_le fun n => hNY n : (⨆ n, N (2 * n + 1)) ≤ Y) hy
    · rintro _ ⟨y, -, rfl⟩
      exact Ideal.mul_mem_left _ y hg

/-! ### The theorem -/

/-- **Left CS + left semi-Artinian ⟹ left finite uniform dimension.** -/
theorem P_85_left (hcs : IsCSRing R) (hsa : P_177.left R) : P_85.left R := by
  have hsa' : ∃ α, loewySeries R R α = ⊤ :=
    loewyLength_ne_top_iff_exists.mp (loewyLengthLeft_ne_top_iff.mpr hsa)
  rintro ⟨N, hN0, hind⟩
  set S : Set (Ideal R) := {D | (∃ D' : Ideal R, IsCompl D D') ∧ Bad D} with hS
  have htop : (⊤ : Ideal R) ∈ S := ⟨⟨⊥, isCompl_top_bot⟩, N, hN0, hind, fun _ => le_top⟩
  obtain ⟨D, ⟨⟨D', hDD'⟩, hbad⟩, hmin⟩ :=
    (InvImage.wf μ wellFounded_lt).has_min S ⟨_, htop⟩
  obtain ⟨C, C₂, K, hC, hsup, hC₂K, hCK, hbadC, hbadC₂⟩ := exists_split hcs hDD' hbad
  rcases lt_or_lt_of_split hsa' hC hsup hC₂K hCK hbadC.ne_bot with h | h
  · exact hmin C ⟨hC, hbadC⟩ h
  · exact hmin C₂ ⟨⟨K, hC₂K⟩, hbadC₂⟩ h

end CSSemiArtinian

end DartLean
