module

public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.Injectivity.PruferPadicDuality
public import DartLean.Slop.Rings.R_97.PuninskiTriangular
public import DartLean.Slop.Rings.R_97.P_87
import DartLean.Slop.Rings.R_46.Top

/-! # `R_97` is IN on both sides

`R_97.rowU`/`colZ`/`pair`/`pairR`.
-/

@[expose] public section

namespace DartLean

open Triangular MulOpposite R_97

namespace R_97

/-- The first row `{(a, n) : [[a, n], [0, 0]] ∈ L}` of a left ideal `L`, an `ℤ_(2)`-submodule of
`ℤ_(2) ⊕ ℤ(2^∞)`. -/
noncomputable def rowU (L : Ideal R_97) : Submodule R_69 (R_69 × Zpinf) where
  carrier := {u | M u.1 0 u.2 ∈ L}
  add_mem' := fun {u v} hu hv => by
    have := L.add_mem hu hv
    rw [M_add_M, add_zero] at this
    exact this
  zero_mem' := by simp
  smul_mem' := fun c u hu => by
    have := L.mul_mem_left (M c 0 0) hu
    rw [M_mul_M, mul_zero, smul_zero, add_zero] at this
    exact this

theorem mem_rowU {L : Ideal R_97} {u : R_69 × Zpinf} : u ∈ rowU L ↔ M u.1 0 u.2 ∈ L := Iff.rfl

theorem mem_rowU_of_mem {L : Ideal R_97} {x : R_97} (hx : x ∈ L) : (entA x, entN x) ∈ rowU L := by
  rw [mem_rowU]
  have := L.mul_mem_left (M 1 0 0) hx
  rw [eq_M x, M_mul_M] at this
  simpa using this

/-- A nonzero `(2,2)` entry puts the whole of `0 ⊕ ℤ(2^∞)` into the first row. -/
theorem off_mem_rowU {L : Ideal R_97} {x : R_97} (hx : x ∈ L) (hb : entB x ≠ 0) (n : Zpinf) :
    ((0 : R_69), n) ∈ rowU L := by
  obtain ⟨m, hm⟩ := Zpinf.exists_smul_eq hb n
  rw [mem_rowU]
  have := L.mul_mem_left (M 0 0 m) hx
  rw [eq_M x, M_mul_M, hm, zero_mul, zero_mul, zero_smul, zero_add] at this
  exact this

/-- The pairing `(a, n) ↦ a ν + β n` of `ℤ_(2) ⊕ ℤ(2^∞)` against `(ν, β) ∈ ℤ(2^∞) ⊕ ℤ₂`. -/
noncomputable def pair (ν : Zpinf) (β : ℤ_[2]) : (R_69 × Zpinf) →ₗ[R_69] Zpinf where
  toFun u := u.1 • ν + β • u.2
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, smul_add]
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul,
      r69_smul_comm c β]

theorem pair_apply (ν : Zpinf) (β : ℤ_[2]) (u : R_69 × Zpinf) :
    pair ν β u = u.1 • ν + β • u.2 := rfl

/-- The second column `{(n, b) : [[0, n], [0, b]] ∈ K}` of a right ideal `K` (a left ideal of
`R_97ᵐᵒᵖ`), a `ℤ₂`-submodule of `ℤ(2^∞) ⊕ ℤ₂`. -/
noncomputable def colZ (K : Ideal R_97ᵐᵒᵖ) : Submodule ℤ_[2] (Zpinf × ℤ_[2]) where
  carrier := {z | op (M 0 z.2 z.1) ∈ K}
  add_mem' := fun {u v} hu hv => by
    have := K.add_mem hu hv
    rw [← op_add, M_add_M, add_zero] at this
    exact this
  zero_mem' := by simp
  smul_mem' := fun c u hu => by
    have := K.mul_mem_left (op (M 0 c 0)) hu
    rw [← op_mul, M_mul_M, mul_zero, smul_zero, zero_add, mul_comm] at this
    exact this

theorem mem_colZ {K : Ideal R_97ᵐᵒᵖ} {z : Zpinf × ℤ_[2]} : z ∈ colZ K ↔ op (M 0 z.2 z.1) ∈ K :=
  Iff.rfl

theorem mem_colZ_of_mem {K : Ideal R_97ᵐᵒᵖ} {x : R_97ᵐᵒᵖ} (hx : x ∈ K) :
    (entN x.unop, entB x.unop) ∈ colZ K := by
  rw [mem_colZ]
  have := K.mul_mem_left (op (M 0 1 0)) hx
  rw [DartLean.R_97.opmul, eq_M x.unop, M_mul_M] at this
  simpa using this

/-- A nonzero `(1,1)` entry puts the whole of `ℤ(2^∞) ⊕ 0` into the second column. -/
theorem off_mem_colZ {K : Ideal R_97ᵐᵒᵖ} {x : R_97ᵐᵒᵖ} (hx : x ∈ K) (ha : entA x.unop ≠ 0)
    (n : Zpinf) : (n, (0 : ℤ_[2])) ∈ colZ K := by
  obtain ⟨m, hm⟩ := Zpinf.exists_r69_smul_eq ha n
  rw [mem_colZ]
  have := K.mul_mem_left (op (M 0 0 m)) hx
  rw [DartLean.R_97.opmul, eq_M x.unop, M_mul_M, hm, mul_zero, mul_zero, zero_smul, add_zero] at this
  exact this

/-- The pairing `(n, b) ↦ α n + b ν` of `ℤ(2^∞) ⊕ ℤ₂` against `(α, ν) ∈ ℤ_(2) ⊕ ℤ(2^∞)`. -/
noncomputable def pairR (α : R_69) (ν : Zpinf) : (Zpinf × ℤ_[2]) →ₗ[ℤ_[2]] Zpinf where
  toFun z := α • z.1 + z.2 • ν
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, smul_add]
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul,
      r69_smul_comm α c]

theorem pairR_apply (α : R_69) (ν : Zpinf) (z : Zpinf × ℤ_[2]) :
    pairR α ν z = α • z.1 + z.2 • ν := rfl

end R_97

open R_97

/-- **`R_97` is a left Ikeda–Nakayama ring** (`PROP_000106`, left): `r(L₁ ∩ L₂) = r(L₁) + r(L₂)`
for left ideals.  Writing `a = [[α, ν], [0, β]]`, `x a = 0` for `x ∈ L` says: `x₁₁ α = 0`,
`x₂₂ β = 0` and the pairing `x₁₁ ν + β x₁₂` vanishes on the first row `U(L)`.  The pairing part
splits by injectivity of `ℤ(2^∞)` over `ℤ_(2)` (`Zpinf.exists_split_of_baer`) together with
`Hom(ℤ_(2) ⊕ ℤ(2^∞), ℤ(2^∞)) = ℤ(2^∞) ⊕ ℤ₂`; the `α`-part splits because two first rows with
nonzero `(1,1)` entries share a nonzero `(d, 0)`; and the `β`-part is automatic, since a nonzero
`(2,2)` entry in `Lᵢ` forces `0 ⊕ ℤ(2^∞) ⊆ U(Lᵢ)`. -/
@[dart_ring_property]
theorem P_106_left_R_97 : P_106.left R_97 := by
  intro L₁ L₂ a
  constructor
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]
  intro ha
  obtain ⟨α, β, ν, rfl⟩ := exists_M a
  have hcap : ∀ u ∈ rowU L₁ ⊓ rowU L₂, u.1 * α = 0 ∧ pair ν β u = 0 := fun u hu => by
    have := ha (M u.1 0 u.2) (Submodule.mem_inf.mpr ⟨hu.1, hu.2⟩)
    rw [M_mul_M, M_eq_zero_iff] at this
    exact ⟨this.1, by rw [pair_apply]; simpa using this.2.2⟩
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := Zpinf.exists_split_of_baer Zpinf.baer_r69 (rowU L₁) (rowU L₂)
    (pair ν β) fun u hu => (hcap u hu).2
  obtain ⟨ν₁, β₁, hΦ⟩ := Zpinf.r69Hom_eq Φ
  -- the `α`-split
  obtain ⟨α₁, α₂, hα, hα₁, hα₂⟩ : ∃ α₁ α₂ : R_69, α = α₁ + α₂ ∧
      (∀ u ∈ rowU L₁, u.1 * α₁ = 0) ∧ ∀ u ∈ rowU L₂, u.1 * α₂ = 0 := by
    by_cases h₁ : ∀ u ∈ rowU L₁, u.1 = 0
    · exact ⟨α, 0, by rw [add_zero], fun u hu => by rw [h₁ u hu, zero_mul],
        fun u _ => mul_zero _⟩
    by_cases h₂ : ∀ u ∈ rowU L₂, u.1 = 0
    · exact ⟨0, α, by rw [zero_add], fun u _ => mul_zero _,
        fun u hu => by rw [h₂ u hu, zero_mul]⟩
    push Not at h₁ h₂
    obtain ⟨u, hu, hu0⟩ := h₁
    obtain ⟨w, hw, hw0⟩ := h₂
    obtain ⟨k₁, hk₁⟩ := Zpinf.exists_two_pow_smul_eq_zero u.2
    obtain ⟨k₂, hk₂⟩ := Zpinf.exists_two_pow_smul_eq_zero w.2
    set K := k₁ + k₂
    have hkill : ∀ v : Zpinf, ((2 : ℤ_[2]) ^ k₁) • v = 0 ∨ ((2 : ℤ_[2]) ^ k₂) • v = 0 →
        ((2 : R_69) ^ K) • v = 0 := fun v hv => by
      rw [r69_two_pow_smul]
      rcases hv with hv | hv
      · exact Zpinf.two_pow_smul_eq_zero_of_le hv (by omega)
      · exact Zpinf.two_pow_smul_eq_zero_of_le hv (by omega)
    have h1 : ((2 : R_69) ^ K * w.1) • u ∈ rowU L₁ := (rowU L₁).smul_mem _ hu
    have h2 : ((2 : R_69) ^ K * u.1) • w ∈ rowU L₂ := (rowU L₂).smul_mem _ hw
    have heq : ((2 : R_69) ^ K * w.1) • u = ((2 : R_69) ^ K * u.1) • w := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.smul_snd]
        rw [mul_comm, mul_smul, hkill _ (Or.inl hk₁), smul_zero, mul_comm, mul_smul,
          hkill _ (Or.inr hk₂), smul_zero]
    have hd := (hcap _ ⟨h1, heq ▸ h2⟩).1
    simp only [Prod.smul_fst, smul_eq_mul] at hd
    have hne : (2 : R_69) ^ K * w.1 * u.1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ R_69_two_ne_zero) hw0) hu0
    have hα0 : α = 0 := (mul_eq_zero.mp hd).resolve_left hne
    exact ⟨0, 0, by rw [hα0, add_zero], fun u _ => mul_zero _, fun u _ => mul_zero _⟩
  refine ⟨M α₁ β₁ ν₁, M α₂ (β - β₁) (ν - ν₁), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [eq_M x, M_mul_M, M_eq_zero_iff]
    refine ⟨hα₁ _ (mem_rowU_of_mem hx), ?_, ?_⟩
    · by_cases hb : entB x = 0
      · rw [hb, zero_mul]
      · have : β₁ = 0 := Zpinf.eq_zero_of_forall_smul_eq_zero fun n => by
          have := hΦ₁ _ (off_mem_rowU hx hb n)
          rwa [hΦ, zero_smul, zero_add] at this
        rw [this, mul_zero]
    · have := hΦ₁ _ (mem_rowU_of_mem hx)
      rwa [hΦ] at this
  · rw [eq_M x, M_mul_M, M_eq_zero_iff]
    refine ⟨hα₂ _ (mem_rowU_of_mem hx), ?_, ?_⟩
    · by_cases hb : entB x = 0
      · rw [hb, zero_mul]
      · have : β - β₁ = 0 := Zpinf.eq_zero_of_forall_smul_eq_zero fun n => by
          have := hΦ₂ _ (off_mem_rowU hx hb n)
          rw [hΦ, pair_apply, zero_smul, zero_add, zero_smul, zero_add] at this
          rw [sub_smul, this, sub_self]
        rw [this, mul_zero]
    · have := hΦ₂ _ (mem_rowU_of_mem hx)
      rw [hΦ, pair_apply] at this
      simp only at this
      rw [smul_sub, sub_smul, sub_add_sub_comm, this, sub_self]
  · rw [M_add_M, ← hα, add_sub_cancel, add_sub_cancel]

/-- **`R_97` is a right Ikeda–Nakayama ring** (`PROP_000106`, right):
`l(K₁ ∩ K₂) = l(K₁) + l(K₂)` for right ideals.  Writing `a = [[α, ν], [0, β]]`, `a x = 0` for
`x ∈ K` says: `α x₁₁ = 0`, `β x₂₂ = 0` and the pairing `α x₁₂ + x₂₂ ν` vanishes on the second
column `Z(K) ⊆ ℤ(2^∞) ⊕ ℤ₂`.  Injectivity of `ℤ(2^∞)` over `ℤ₂` splits the pairing as
`Φ + (pairing - Φ)` with `Φ(n, b) = β' n + b ν₁`, `β' ∈ ℤ₂`; the one subtlety is to replace `β'`
by some `α₁ ∈ ℤ_(2)` — `0` if `ℤ(2^∞) ⊕ 0 ⊆ Z(K₁)`, `α` if `ℤ(2^∞) ⊕ 0 ⊆ Z(K₂)`, and otherwise an
integer approximation of `β'` on the (then bounded) `ℤ(2^∞)`-coordinates of both columns. -/
@[dart_ring_property]
theorem P_106_right_R_97 : P_106.right R_97 := by
  intro K₁ K₂ a
  constructor
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]
  intro ha
  obtain ⟨α, β, ν, hae⟩ := exists_M a.unop
  have hae' : a = op (M α β ν) := by rw [← hae, op_unop]
  subst hae'
  -- the annihilation condition, read entrywise
  have hmul : ∀ (α' : R_69) (β' : ℤ_[2]) (ν' : Zpinf) (x : R_97ᵐᵒᵖ),
      x * op (M α' β' ν') = 0 ↔ α' * entA x.unop = 0 ∧ β' * entB x.unop = 0 ∧
        α' • entN x.unop + entB x.unop • ν' = 0 := fun α' β' ν' x => by
    rw [← op_unop x, ← op_mul, op_eq_zero_iff, unop_op, eq_M x.unop, M_mul_M, M_eq_zero_iff]
    simp
  have hcap : ∀ z ∈ colZ K₁ ⊓ colZ K₂, β * z.2 = 0 ∧ pairR α ν z = 0 := fun z hz => by
    have := (hmul α β ν _).mp (ha _ (Submodule.mem_inf.mpr ⟨hz.1, hz.2⟩))
    simp only [unop_op, entA_M, entB_M, entN_M] at this
    exact ⟨this.2.1, this.2.2⟩
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := Zpinf.exists_split_of_baer Zpinf.baer_padic (colZ K₁) (colZ K₂)
    (pairR α ν) fun z hz => (hcap z hz).2
  obtain ⟨β', ν₁, hΦ⟩ := Zpinf.padicHom_eq Φ
  -- if a column contains `ℤ(2^∞) ⊕ 0`, `β'` is determined there
  have htop₁ : (∀ n : Zpinf, (n, (0 : ℤ_[2])) ∈ colZ K₁) → β' = 0 := fun h =>
    Zpinf.eq_zero_of_forall_smul_eq_zero fun n => by
      have := hΦ₁ _ (h n)
      rwa [hΦ, zero_smul, add_zero] at this
  have htop₂ : (∀ n : Zpinf, (n, (0 : ℤ_[2])) ∈ colZ K₂) → ∀ n : Zpinf, β' • n = α • n :=
    fun h n => by
      have := hΦ₂ _ (h n)
      rwa [hΦ, pairR_apply, zero_smul, add_zero, zero_smul, add_zero] at this
  have hbdd : ∀ (K : Ideal R_97ᵐᵒᵖ) (J : ℕ), (∀ z ∈ colZ K, ((2 : ℤ_[2]) ^ J) • z.1 = 0) →
      ∀ x ∈ K, entA x.unop = 0 := fun K J hJ x hx => by
    by_contra h0
    exact two_pow_smul_gen_succ_ne_zero J (hJ _ (off_mem_colZ hx h0 (Zpinf.gen (J + 1))))
  -- the `ℤ_(2)`-replacement `α₁` of `β'`
  obtain ⟨α₁, hα₁Z, hα₁K₁, hα₁K₂⟩ : ∃ α₁ : R_69,
      (∀ z ∈ colZ K₁ ⊔ colZ K₂, α₁ • z.1 = β' • z.1) ∧
      (∀ x ∈ K₁, α₁ * entA x.unop = 0) ∧ ∀ x ∈ K₂, (α - α₁) * entA x.unop = 0 := by
    rcases Zpinf.top_or_bounded (colZ K₁) with h₁ | ⟨J₁, hJ₁⟩
    · have hβ' := htop₁ h₁
      refine ⟨0, fun z _ => by rw [hβ', zero_smul, zero_smul], fun x _ => zero_mul _,
        fun x hx => ?_⟩
      by_cases hx0 : entA x.unop = 0
      · rw [hx0, mul_zero]
      · have : α = 0 := r69_eq_zero_of_forall_smul_eq_zero fun n => by
          rw [← htop₂ (off_mem_colZ hx hx0) n, hβ', zero_smul]
        rw [this, sub_zero, zero_mul]
    rcases Zpinf.top_or_bounded (colZ K₂) with h₂ | ⟨J₂, hJ₂⟩
    · refine ⟨α, fun z _ => (htop₂ h₂ _).symm, fun x hx => ?_, fun x _ => by
        rw [sub_self, zero_mul]⟩
      rw [hbdd K₁ J₁ hJ₁ x hx, mul_zero]
    obtain ⟨m, hm⟩ := Zpinf.exists_int_smul_eq_of_bounded β' (J₁ + J₂)
    refine ⟨(m : R_69), fun z hz => ?_, fun x hx => by rw [hbdd K₁ J₁ hJ₁ x hx, mul_zero],
      fun x hx => by rw [hbdd K₂ J₂ hJ₂ x hx, mul_zero]⟩
    rw [Zpinf.r69_smul_def, map_intCast]
    refine hm _ ?_
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    rw [Prod.fst_add, smul_add, Zpinf.two_pow_smul_eq_zero_of_le (hJ₁ y hy) (by omega),
      Zpinf.two_pow_smul_eq_zero_of_le (hJ₂ w hw) (by omega), add_zero]
  -- the `β`-split
  obtain ⟨β₁, hβ₁, hβ₂⟩ : ∃ β₁ : ℤ_[2], (∀ z ∈ colZ K₁, β₁ * z.2 = 0) ∧
      ∀ z ∈ colZ K₂, (β - β₁) * z.2 = 0 := by
    by_cases h₁ : ∀ z ∈ colZ K₁, z.2 = 0
    · exact ⟨β, fun z hz => by rw [h₁ z hz, mul_zero], fun z _ => by rw [sub_self, zero_mul]⟩
    by_cases h₂ : ∀ z ∈ colZ K₂, z.2 = 0
    · exact ⟨0, fun z _ => zero_mul _, fun z hz => by rw [h₂ z hz, mul_zero]⟩
    push Not at h₁ h₂
    obtain ⟨u, hu, hu0⟩ := h₁
    obtain ⟨w, hw, hw0⟩ := h₂
    obtain ⟨k₁, hk₁⟩ := Zpinf.exists_two_pow_smul_eq_zero u.1
    obtain ⟨k₂, hk₂⟩ := Zpinf.exists_two_pow_smul_eq_zero w.1
    set K := k₁ + k₂
    have h1 : ((2 : ℤ_[2]) ^ K * w.2) • u ∈ colZ K₁ := (colZ K₁).smul_mem _ hu
    have h2 : ((2 : ℤ_[2]) ^ K * u.2) • w ∈ colZ K₂ := (colZ K₂).smul_mem _ hw
    have heq : ((2 : ℤ_[2]) ^ K * w.2) • u = ((2 : ℤ_[2]) ^ K * u.2) • w := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst]
        rw [mul_comm, mul_smul, Zpinf.two_pow_smul_eq_zero_of_le hk₁ (by omega), smul_zero,
          mul_comm, mul_smul, Zpinf.two_pow_smul_eq_zero_of_le hk₂ (by omega), smul_zero]
      · simp only [Prod.smul_snd, smul_eq_mul]; ring
    have hd := (hcap _ ⟨h1, heq ▸ h2⟩).1
    simp only [Prod.smul_snd, smul_eq_mul] at hd
    have hne : (2 : ℤ_[2]) ^ K * w.2 * u.2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hw0) hu0
    have hβ0 : β = 0 := (mul_eq_zero.mp hd).resolve_right hne
    exact ⟨0, fun z _ => zero_mul _, fun z _ => by rw [hβ0, sub_zero, zero_mul]⟩
  refine ⟨op (M α₁ β₁ ν₁), op (M (α - α₁) (β - β₁) (ν - ν₁)), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hz := mem_colZ_of_mem hx
    rw [hmul]
    refine ⟨hα₁K₁ x hx, hβ₁ _ hz, ?_⟩
    have := hΦ₁ _ hz
    rw [hΦ] at this
    rw [hα₁Z _ (Submodule.mem_sup_left hz)]
    exact this
  · have hz := mem_colZ_of_mem hx
    rw [hmul]
    refine ⟨hα₁K₂ x hx, hβ₂ _ hz, ?_⟩
    have := hΦ₂ _ hz
    rw [hΦ, pairR_apply] at this
    simp only at this
    rw [sub_smul, hα₁Z _ (Submodule.mem_sup_right hz), smul_sub, sub_add_sub_comm, ← this,
      sub_self]
  · rw [← op_add, M_add_M, add_sub_cancel, add_sub_cancel, add_sub_cancel]

end DartLean
