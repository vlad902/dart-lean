module

public import DartLean.Slop.Rings.R_222.Subsets
public import DartLean.Slop.Rings.R_222.GlobalDim
public import DartLean.Slop.Socle.SocleLayersLoewy

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222`: dimensions

* **Cardinality `𝔠`** (`R_222.mk_eq_continuum`).
* **Left global dimension `2`** (`R_222.GD.globalDimension_eq_two`): every left ideal has
  projective dimension `≤ 1`, and the left ideal `I` is not projective.
* **Left Loewy length `ω + 1`.**  Let `Iₙ` be the elements whose rows `≥ n` vanish.  Modulo
  `Iₖ`, an element `r` acts on `I_{k+1}` as the scalar `r_{kk}`, so `I_{k+1}/Iₖ` is semisimple
  and `Iₙ ⊆ Lₙ` (the `n`-th Loewy term); hence `I = ⋃ Iₙ ⊆ L_ω`, and `R/I ≅ ℚ` is simple, so
  `L_{ω+1} = R`.  On the other hand `J` kills each layer `L_{k+1}/L_k`, so `1 ∈ Lₙ` would give
  `E₀ₙ = E₀₁ E₁₂ ⋯ E_{n-1,n} · 1 ∈ L₀ = 0`; thus `L_ω = ⋃ Lₙ ≠ R`. -/

namespace R_222.Loewy

open R_222.GD

theorem rowsFrom_mul_right {k : ℕ} {x : R_222} (hx : RowsFrom k x) (a : R_222) :
    RowsFrom k (x * a) := fun i hi j => by
  rw [e_mul]
  exact Finset.sum_eq_zero fun l _ => by rw [hx i hi l, zero_mul]

theorem e_mul_of_rowsFrom {k : ℕ} {g : R_222} (hg : RowsFrom (k + 1) g) (a : R_222) {i : ℕ}
    (hi : k ≤ i) (j : ℕ) : e (a * g) i j = if i = k then e a k k * e g k j else 0 := by
  rw [e_mul]
  split_ifs with hik
  · subst hik
    by_cases hkj : i ≤ j
    · rw [Finset.sum_eq_single i]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h | h
        · rw [e_eq_zero_of_lt a h, zero_mul]
        · rw [hg l h j, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [e_eq_zero_of_lt g (by omega : j < i), mul_zero]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [e_eq_zero_of_lt a (by omega : l < i), zero_mul]
  · refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l < i
    · rw [e_eq_zero_of_lt a hl, zero_mul]
    · rw [hg l (by omega) j, mul_zero]

theorem e_algebraMap_mul (q : ℚ) (y : R_222) (i j : ℕ) :
    e (algebraMap ℚ R_222 q * y) i j = q * e y i j := by
  rw [← Algebra.smul_def, e_smul]

/-- **The layers `Iₙ` sit inside the Loewy series.** -/
theorem mem_loewySeries_of_rowsFrom (n : ℕ) {x : R_222} (hx : RowsFrom n x) :
    x ∈ loewySeries R_222 R_222 (n : Ordinal.{0}) := by
  refine LoewyLayers.mem_loewySeries_of_layers (n := n) (P := RowsFrom)
    (G := fun k => {g | RowsFrom (k + 1) g}) ?_ ?_ ?_ ?_ n le_rfl x hx
  · intro x hx
    exact ext222 fun i j => by rw [hx i (Nat.zero_le i) j, e_zero]
  · intro k _ x hx a
    exact rowsFrom_mul_right hx a
  · intro k _ x hx
    exact Ideal.subset_span hx
  · intro k _ g hg a ha
    have hak : e a k k ≠ 0 := by
      intro h0
      refine ha fun i hi j => ?_
      rw [e_mul_of_rowsFrom hg a hi]
      split_ifs <;> simp [h0]
    refine ⟨algebraMap ℚ R_222 (e a k k)⁻¹, fun i hi j => ?_⟩
    rw [e_sub, mul_assoc, e_algebraMap_mul, e_mul_of_rowsFrom hg a hi]
    split_ifs with hik
    · subst hik
      rw [← mul_assoc, inv_mul_cancel₀ hak, one_mul, sub_self]
    · rw [mul_zero, hg i (by omega) j, sub_zero]

/-- `J` kills each Loewy layer: `x ∈ L_{k+1}`, `j ∈ J` give `j x ∈ L_k`. -/
theorem jacobson_mul_mem {k : ℕ} {x j : R_222}
    (hx : x ∈ loewySeries R_222 R_222 ((k + 1 : ℕ) : Ordinal.{0}))
    (hj : j ∈ Ring.jacobson R_222) : j * x ∈ loewySeries R_222 R_222 (k : Ordinal.{0}) := by
  rw [loewySeries_natCast_succ, mem_socleSucc] at hx
  set L := loewySeries R_222 R_222 (k : Ordinal.{0})
  have h := Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator R_222 (TauCeti.socle R_222 (R_222 ⧸ L)) hj)
    ⟨_, hx⟩
  have h' : j • L.mkQ x = 0 := congrArg Subtype.val h
  rwa [← map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'

theorem E_mem_jacobson {i j : ℕ} (h : i < j) : E i j ∈ Ring.jacobson R_222 := by
  rw [DartLean.R_222_jacobson_eq, RingHom.mem_ker]
  funext k
  rw [R_222.diagHom_eq_e, e_E h.le]
  simp only [Pi.zero_apply]
  split_ifs with h'
  · omega
  · rfl

/-- No finite Loewy term is all of `R_222`. -/
theorem one_notMem_loewySeries (n : ℕ) : (1 : R_222) ∉ loewySeries R_222 R_222 (n : Ordinal.{0}) := by
  intro h1
  have key : ∀ k, k ≤ n → E (n - k) n ∈ loewySeries R_222 R_222 ((n - k : ℕ) : Ordinal.{0}) := by
    intro k
    induction k with
    | zero =>
      intro _
      have := Submodule.smul_mem _ (E n n) h1
      rw [smul_eq_mul, mul_one] at this
      simpa using this
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      rw [hm] at h
      have h2 := jacobson_mul_mem h (E_mem_jacobson (i := m) (j := m + 1) (by omega))
      rw [E_mul_E (by omega) (by omega)] at h2
      simp only [↓reduceIte] at h2
      rwa [show n - (k + 1) = m by omega]
  have h0 := key n le_rfl
  rw [Nat.sub_self, Nat.cast_zero, loewySeries_zero, Submodule.mem_bot] at h0
  exact E_ne_zero (Nat.zero_le n) h0

/-- Elements with eventually-zero rows. -/
def FinRows (_ : ℕ) (x : R_222) : Prop := ∃ n, RowsFrom n x

theorem finRows_le_omega {x : R_222} (hx : FinRows 0 x) :
    x ∈ loewySeries R_222 R_222 Ordinal.omega0 := by
  obtain ⟨n, hn⟩ := hx
  exact loewySeries_mono (Ordinal.natCast_lt_omega0 n).le (mem_loewySeries_of_rowsFrom n hn)

theorem loewySeries_omega_add_one : loewySeries R_222 R_222 (Ordinal.omega0 + 1) = ⊤ := by
  rw [loewySeries_add_one, eq_top_iff]
  set L := loewySeries R_222 R_222 Ordinal.omega0
  have hmem : (1 : R_222) ∈ socleSucc R_222 R_222 L := by
    rw [mem_socleSucc]
    have hkill : ∀ x, FinRows 0 x → ∀ m : R_222 ⧸ L, x • m = 0 := by
      intro x hx m
      induction m using Submodule.Quotient.induction_on with
      | H a =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        obtain ⟨n, hn⟩ := hx
        exact finRows_le_omega ⟨n, rowsFrom_mul_right hn a⟩
    have hmin : ∀ g ∈ ({1} : Set R_222), ∀ a, ¬ FinRows 0 (a * g) →
        ∃ b, FinRows 0 (b * a * g - g) := by
      rintro g rfl a ha
      rw [mul_one] at ha
      obtain ⟨c, n, hn⟩ := exists_scalar a
      have hc : c ≠ 0 := by
        rintro rfl
        exact ha ⟨n, fun i hi j => by rw [hn i hi j]; simp⟩
      refine ⟨algebraMap ℚ R_222 c⁻¹, n, fun i hi j => ?_⟩
      rw [mul_one, e_sub, e_algebraMap_mul, hn i hi j, e_one]
      split_ifs
      · rw [inv_mul_cancel₀ hc, sub_self]
      · simp
    by_cases h0 : (1 : R_222) • L.mkQ 1 = 0
    · rw [one_smul] at h0
      rw [h0]
      exact zero_mem _
    · have := SocleDiv.isSimpleModule_span_smul (k := 0) (P := FinRows)
        (G := fun _ => ({1} : Set R_222)) hmin hkill rfl h0
      rw [one_smul] at this
      exact TauCeti.le_socle this (Submodule.mem_span_singleton_self _)
  intro x _
  have := Submodule.smul_mem _ x hmem
  rwa [smul_eq_mul, mul_one] at this

end R_222.Loewy

/-- **`DIM_000003`**: `#R_222 = 𝔠`. -/
@[dart_ring_fact]
theorem R_222_card_eq : Cardinal.mk R_222 = Cardinal.continuum := R_222.mk_eq_continuum

/-- **`DIM_000004`, left**: the left global dimension of `R_222` is `2`.  A left ideal inside some
`Iₙ` (rows `≥ n` zero) is projective (a basis adapted to the chain of row spaces splits it off a
free module); hence every left ideal inside `I` is a countable union of projective left ideals and
has `pd ≤ 1`, while a left ideal not inside `I` is finitely generated, hence projective (`R` is
left semihereditary).  The left ideal `I` itself is not projective (`R` is not left hereditary). -/
@[dart_ring_fact]
theorem R_222_globalDimension_eq : globalDimension.{0} R_222 = 2 :=
  R_222.GD.globalDimension_eq_two

/-- **`DIM_000007`, left**: the left Loewy length of `R_222` is `ω + 1`.  The `n`-th Loewy term
contains the elements whose rows `≥ n` vanish, so `L_ω ⊇ I` and `L_{ω+1} = R` (`R/I ≅ ℚ`); but
no `Lₙ` contains `1`, since `J` kills each layer and `E₀₁ E₁₂ ⋯ E_{n-1,n} = E₀ₙ ≠ 0`. -/
@[dart_ring_fact]
theorem R_222_loewyLength_eq :
    loewyLengthLeft R_222 = ((Ordinal.omega0 + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  have hω : loewySeries R_222 R_222 Ordinal.omega0 ≤ ⨆ n : ℕ, loewySeries R_222 R_222 n := by
    rw [loewySeries_limit Ordinal.isSuccLimit_omega0]
    refine iSup_le fun β => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp β.property
    rw [hn]
    exact le_iSup (fun n : ℕ => loewySeries R_222 R_222 (n : Ordinal.{0})) n
  have hne : ¬ loewySeries R_222 R_222 Ordinal.omega0 = ⊤ := by
    intro htop
    have h1 : (1 : R_222) ∈ ⨆ n : ℕ, loewySeries R_222 R_222 n := hω (htop ▸ Submodule.mem_top)
    have hdir : Directed (· ≤ ·) (fun n : ℕ => loewySeries R_222 R_222 (n : Ordinal.{0})) :=
      Monotone.directed_le fun a b hab => loewySeries_mono (by exact_mod_cast hab)
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp h1
    exact R_222.Loewy.one_notMem_loewySeries n hn
  have hle : loewyLengthLeft R_222 ≤ ((Ordinal.omega0 + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) :=
    loewyLength_le_iff.2 R_222.Loewy.loewySeries_omega_add_one
  have hnle : ¬ loewyLengthLeft R_222 ≤ ((Ordinal.omega0 : Ordinal.{0}) : WithTop Ordinal.{0}) :=
    fun h => hne (loewyLength_le_iff.1 h)
  induction hx : loewyLengthLeft R_222 using WithTop.recTopCoe with
  | top => rw [hx] at hle; exact absurd hle (by simp)
  | coe α =>
    rw [hx] at hle hnle
    have h1 : α ≤ Ordinal.omega0 + 1 := WithTop.coe_le_coe.mp hle
    have h2 : Ordinal.omega0 < α := not_le.mp fun h => hnle (WithTop.coe_le_coe.mpr h)
    have : α = Ordinal.omega0 + 1 :=
      le_antisymm h1 (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h2)
    rw [this]

end DartLean
