module

public import DartLean.Slop.Rings.R_100234.NilPolyWords
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Smoktunowicz's operators `R_i` and her Theorem 4

A. Smoktunowicz, *Polynomial rings over nil rings need not be nil*, J. Algebra **233** (2000)
427–436, §2.  Given block lengths `m₀ | m₁ | …` (`m_{i+1} = q_i m_i`) and finite sets
`F_i ⊆ H_{m_i}`, define linear maps `R_i : H_{m_i} → H_{m_i}` by `R₀ = id` and, on a word
`Z b₁ ⋯ b_{q_i - 1}` cut into blocks of length `m_i`,

`R_{i+1}(Z b₁ ⋯ b_{q_i-1}) = c_i(R_i Z) · R_i(b₁) ⋯ R_i(b_{q_i-1})`,

where `c_i : H_{m_i} → H_{m_i}` has kernel exactly `span R_i(F_i)`.  (Smoktunowicz writes the
product in the same order; the order of output factors is immaterial.)

* `blk m T k` is the `k`-block product `b₁ ⋯ b_k ↦ T(b₁) ⋯ T(b_k)`;
* `Data.R` is `R_i`; `Data.R_mul` its multiplicativity on homogeneous elements;
* `Data.thm4` is Smoktunowicz's Theorem 4: `R_L` kills every generator `u s v` of
  `B_{m_{i+1}}(F_i)` (`i < L`) of length `m_L`; `Data.R_hpart_Q` is its linear form.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA

variable {K : Type*} [Field K]

theorem ofW_one : (ofW 1 : FA K (Fin 3)) = 1 := rfl

theorem isHomog_ofW_of {w : Wd} {m : ℕ} (h : w.toList.length = m) :
    IsHomog (ofW w : FA K (Fin 3)) m := h ▸ isHomog_ofW w

/-! ### Block products -/

/-- `blk m T k`: on a word of `k` blocks of length `m`, the product of `T` of the blocks. -/
noncomputable def blk (m : ℕ) (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) :
    ℕ → FA K (Fin 3) →ₗ[K] FA K (Fin 3)
  | 0 => lin fun w => if w = 1 then 1 else 0
  | k + 1 => lin fun w =>
      if w.toList.length = (k + 1) * m then T (ofW (tk m w)) * blk m T k (ofW (dr m w)) else 0

theorem blk_zero_ofW_one (m : ℕ) (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) :
    blk m T 0 (ofW 1) = 1 := by
  simp [blk]

theorem blk_ofW_mul {m k : ℕ} (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) {u v : Wd}
    (hu : u.toList.length = m) (hv : v.toList.length = k * m) :
    blk m T (k + 1) (ofW (u * v)) = T (ofW u) * blk m T k (ofW v) := by
  have hl : (u * v).toList.length = (k + 1) * m := by rw [length_mul]; rw [hu, hv]; ring
  simp only [blk, lin_ofW, hl, ↓reduceIte, tk_mul hu, dr_mul hu]

/-- Bilinear form of `blk_ofW_mul`. -/
theorem blk_mul {m k : ℕ} (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) {x y : FA K (Fin 3)}
    (hx : IsHomog x m) (hy : IsHomog y (k * m)) :
    blk m T (k + 1) (x * y) = T x * blk m T k y := by
  refine IsHomog.induction hx (P := fun z => blk m T (k + 1) (z * y) = T z * blk m T k y)
    (by simp) ?_ ?_
  · intro a b ha hb; rw [add_mul, map_add, ha, hb, map_add, add_mul]
  · intro u c hu
    refine IsHomog.induction hy (P := fun z => blk m T (k + 1) (c • ofW u * z) =
      T (c • ofW u) * blk m T k z) (by simp) ?_ ?_
    · intro a b ha hb; rw [mul_add, map_add, ha, hb, map_add, mul_add]
    · intro v d hv
      rw [smul_mul_assoc, mul_smul_comm, ofW_mul, map_smul, map_smul, blk_ofW_mul T hu hv,
        map_smul, map_smul, smul_mul_assoc, mul_smul_comm]

theorem blk_zero_homog {m : ℕ} (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) {x : FA K (Fin 3)}
    (hx : IsHomog x 0) : ∃ c : K, x = c • 1 ∧ blk m T 0 x = c • 1 := by
  refine IsHomog.induction hx (P := fun z => ∃ c : K, z = c • 1 ∧ blk m T 0 z = c • 1)
    ⟨0, by simp, by simp⟩ ?_ ?_
  · rintro a b ⟨c, rfl, hc⟩ ⟨d, rfl, hd⟩
    exact ⟨c + d, by rw [add_smul], by rw [map_add, hc, hd, add_smul]⟩
  · intro w c hw
    have : w = 1 := (fun h => FreeMonoid.ext (List.length_eq_zero_iff.mp h)) hw
    subst this
    exact ⟨c, rfl, by rw [map_smul, blk_zero_ofW_one]⟩

/-- `blk` is multiplicative across a block boundary. -/
theorem blk_append {m : ℕ} (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) (k k' : ℕ)
    {x y : FA K (Fin 3)} (hx : IsHomog x (k * m)) (hy : IsHomog y (k' * m)) :
    blk m T (k + k') (x * y) = blk m T k x * blk m T k' y := by
  induction k generalizing x with
  | zero =>
    obtain ⟨c, rfl, hc⟩ := blk_zero_homog (m := m) T (by simpa using hx)
    rw [hc, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul, zero_add]
  | succ k ih =>
    refine IsHomog.induction hx (P := fun z => blk m T (k + 1 + k') (z * y) =
      blk m T (k + 1) z * blk m T k' y) (by simp) ?_ ?_
    · intro a b ha hb; rw [add_mul, map_add, ha, hb, map_add, add_mul]
    · intro u c hu
      have hu1 : (tk m u).toList.length = m := length_tk (by rw [hu]; nlinarith)
      have hu2 : (dr m u).toList.length = k * m := by rw [length_dr, hu]; ring_nf; omega
      rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ← tk_mul_dr m u, ← ofW_mul,
        mul_assoc, show k + 1 + k' = (k + k') + 1 by ring,
        blk_mul T (isHomog_ofW_of hu1) (by
          have := isHomog_mul (isHomog_ofW_of (K := K) hu2) hy
          rwa [show k * m + k' * m = (k + k') * m by ring] at this),
        blk_mul T (isHomog_ofW_of hu1) (isHomog_ofW_of hu2),
        ih (isHomog_ofW_of hu2), mul_assoc]

theorem isHomog_blk {m : ℕ} (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3))
    (hT : ∀ x, IsHomog x m → IsHomog (T x) m) (k : ℕ) {x : FA K (Fin 3)}
    (hx : IsHomog x (k * m)) : IsHomog (blk m T k x) (k * m) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨c, -, hc⟩ := blk_zero_homog (m := m) T (by simpa using hx)
    have h1 : IsHomog (1 : FA K (Fin 3)) 0 := isHomog_ofW (K := K) (1 : Wd)
    rw [hc]; simpa using isHomog_smul c h1
  | succ k ih =>
    refine IsHomog.induction hx (P := fun z => IsHomog (blk m T (k + 1) z) ((k + 1) * m))
      (by simpa using isHomog_zero (K := K) (σ := Fin 3) _) (fun a b ha hb => by
        rw [map_add]; exact isHomog_add ha hb) ?_
    intro u c hu
    have hu1 : (tk m u).toList.length = m := length_tk (by rw [hu]; nlinarith)
    have hu2 : (dr m u).toList.length = k * m := by rw [length_dr, hu]; ring_nf; omega
    rw [map_smul, ← tk_mul_dr m u, blk_ofW_mul T hu1 hu2]
    refine isHomog_smul c ?_
    have := isHomog_mul (hT _ (isHomog_ofW_of (K := K) hu1)) (ih (isHomog_ofW_of hu2))
    rwa [show m + k * m = (k + 1) * m by ring] at this

/-! ### The maps `c_i` -/

/-- A linear map into `H_m` whose kernel on `H_m` is exactly `U ⊓ H_m`. -/
theorem exists_cmap (m : ℕ) (U : Submodule K (FA K (Fin 3))) :
    ∃ c : FA K (Fin 3) →ₗ[K] FA K (Fin 3), (∀ x, IsHomog (c x) m) ∧
      (∀ x ∈ U, IsHomog x m → c x = 0) ∧ (∀ x, IsHomog x m → c x = 0 → x ∈ U) := by
  set V := Hs K m
  set U' : Submodule K V := (U ⊓ V).comap V.subtype
  obtain ⟨Q, hQ⟩ := U'.exists_isCompl
  let pr : V →ₗ[K] Q := Q.projectionOnto U' hQ.symm
  have hker : LinearMap.ker pr = U' := Submodule.ker_projectionOnto hQ.symm
  let h0 : FA K (Fin 3) →ₗ[K] V := LinearMap.codRestrict V (hpart m) (isHomog_hpart m)
  refine ⟨V.subtype ∘ₗ Q.subtype ∘ₗ pr ∘ₗ h0, fun x => (pr (h0 x)).val.property, ?_, ?_⟩
  · intro x hxU hx
    have hmem : h0 x ∈ U' := by
      change hpart m x ∈ U ⊓ V
      rw [hpart_eq_self hx]; exact ⟨hxU, hx⟩
    rw [← hker] at hmem
    simp [LinearMap.mem_ker.mp hmem]
  · intro x hx hc
    have h1 : pr (h0 x) = 0 := by
      apply Subtype.ext; apply Subtype.ext; simpa using hc
    have h2 : h0 x ∈ U' := hker ▸ LinearMap.mem_ker.mpr h1
    have h3 : hpart m x ∈ U ⊓ V := h2
    rw [hpart_eq_self hx] at h3
    exact h3.1

/-- The chosen map `c` for `(m, U)`. -/
noncomputable def cmap (m : ℕ) (U : Submodule K (FA K (Fin 3))) :
    FA K (Fin 3) →ₗ[K] FA K (Fin 3) :=
  Classical.choose (exists_cmap m U)

theorem isHomog_cmap (m : ℕ) (U : Submodule K (FA K (Fin 3))) (x : FA K (Fin 3)) :
    IsHomog (cmap m U x) m :=
  (Classical.choose_spec (exists_cmap m U)).1 x

theorem cmap_eq_zero {m : ℕ} {U : Submodule K (FA K (Fin 3))} {x : FA K (Fin 3)}
    (hxU : x ∈ U) (hx : IsHomog x m) : cmap m U x = 0 :=
  (Classical.choose_spec (exists_cmap m U)).2.1 x hxU hx

theorem mem_of_cmap_eq_zero {m : ℕ} {U : Submodule K (FA K (Fin 3))} {x : FA K (Fin 3)}
    (hx : IsHomog x m) (hc : cmap m U x = 0) : x ∈ U :=
  (Classical.choose_spec (exists_cmap m U)).2.2 x hx hc

/-! ### The data and the maps `R_i` -/

/-- Parameters of the construction: `m₀`, block counts `q_i`, finite sets `F_i`. -/
structure Data (K : Type*) [Field K] where
  m0 : ℕ
  q : ℕ → ℕ
  F : ℕ → Finset (FA K (Fin 3))

namespace Data

variable (D : Data K)

/-- Block lengths: `m₀`, `m_{i+1} = q_i m_i`. -/
def m : ℕ → ℕ
  | 0 => D.m0
  | i + 1 => D.q i * m i

theorem m_succ (i : ℕ) : D.m (i + 1) = D.q i * D.m i := rfl

mutual
/-- Smoktunowicz's operators `R_i`. -/
noncomputable def R : ℕ → FA K (Fin 3) →ₗ[K] FA K (Fin 3)
  | 0 => hpart D.m0
  | i + 1 => lin fun w =>
      if w.toList.length = D.m (i + 1) then
        c i (R i (ofW (tk (D.m i) w))) *
          blk (D.m i) (R i) (D.q i - 1) (ofW (dr (D.m i) w))
      else 0

/-- `c_i`, with kernel `span R_i(F_i)` on `H_{m_i}`. -/
noncomputable def c : ℕ → FA K (Fin 3) →ₗ[K] FA K (Fin 3)
  | i => cmap (D.m i) (Submodule.span K ((R i) '' (D.F i : Set (FA K (Fin 3)))))
end

theorem c_def (i : ℕ) :
    D.c i = cmap (D.m i) (Submodule.span K ((D.R i) '' (D.F i : Set (FA K (Fin 3))))) := by
  rw [c]

theorem R_zero : D.R 0 = hpart D.m0 := by rw [R]

theorem R_succ_ofW (i : ℕ) (w : Wd) :
    D.R (i + 1) (ofW w) = if w.toList.length = D.m (i + 1) then
        D.c i (D.R i (ofW (tk (D.m i) w))) *
          blk (D.m i) (D.R i) (D.q i - 1) (ofW (dr (D.m i) w))
      else 0 := by
  rw [R, lin_ofW]

theorem isHomog_c (i : ℕ) (x : FA K (Fin 3)) : IsHomog (D.c i x) (D.m i) := by
  rw [c_def]; exact isHomog_cmap _ _ _

/-- Standing hypotheses on the data. -/
structure Hyp : Prop where
  m0_pos : 0 < D.m0
  q_ge : ∀ i, 2 ≤ D.q i
  F_homog : ∀ i, ∀ s ∈ D.F i, IsHomog s (D.m i)

variable {D}

theorem m_pos (hD : D.Hyp) (i : ℕ) : 0 < D.m i := by
  induction i with
  | zero => exact hD.m0_pos
  | succ i ih => rw [m_succ]; have := hD.q_ge i; positivity

theorem m_succ_eq (hD : D.Hyp) (i : ℕ) : D.m (i + 1) = D.m i + (D.q i - 1) * D.m i := by
  have := hD.q_ge i
  rw [m_succ]
  zify [show 1 ≤ D.q i by omega]
  ring

theorem m_dvd (i j : ℕ) (h : i ≤ j) : D.m i ∣ D.m j := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => rw [m_succ]; exact ih.mul_left _

theorem m_lt (hD : D.Hyp) (i : ℕ) : D.m i < D.m (i + 1) := by
  rw [m_succ]; have := hD.q_ge i; have := m_pos hD i; nlinarith

theorem m_mono (hD : D.Hyp) {i j : ℕ} (h : i ≤ j) : D.m i ≤ D.m j :=
  Nat.le_of_dvd (m_pos hD j) (m_dvd i j h)

theorem m_strictMono (hD : D.Hyp) {i j : ℕ} (h : i < j) : D.m i < D.m j :=
  lt_of_lt_of_le (m_lt hD i) (m_mono hD h)

theorem R_mul_ofW (hD : D.Hyp) (i : ℕ) {u v : Wd} (hu : u.toList.length = D.m i)
    (hv : v.toList.length = (D.q i - 1) * D.m i) :
    D.R (i + 1) (ofW (u * v)) = D.c i (D.R i (ofW u)) * blk (D.m i) (D.R i) (D.q i - 1) (ofW v) := by
  have hl : (u * v).toList.length = D.m (i + 1) := by rw [length_mul, hu, hv, m_succ_eq hD]
  rw [R_succ_ofW]
  simp only [hl, ↓reduceIte, tk_mul hu, dr_mul hu]

/-- Multiplicativity of `R_{i+1}` on homogeneous elements. -/
theorem R_mul (hD : D.Hyp) (i : ℕ) {x y : FA K (Fin 3)} (hx : IsHomog x (D.m i))
    (hy : IsHomog y ((D.q i - 1) * D.m i)) :
    D.R (i + 1) (x * y) = D.c i (D.R i x) * blk (D.m i) (D.R i) (D.q i - 1) y := by
  refine IsHomog.induction hx (P := fun z => D.R (i + 1) (z * y) =
    D.c i (D.R i z) * blk (D.m i) (D.R i) (D.q i - 1) y) (by simp) ?_ ?_
  · intro a b ha hb; rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul]
  · intro u e hu
    refine IsHomog.induction hy (P := fun z => D.R (i + 1) (e • ofW u * z) =
      D.c i (D.R i (e • ofW u)) * blk (D.m i) (D.R i) (D.q i - 1) z) (by simp) ?_ ?_
    · intro a b ha hb; rw [mul_add, map_add, ha, hb, map_add, mul_add]
    · intro v d hv
      rw [smul_mul_assoc, mul_smul_comm, ofW_mul, map_smul, map_smul, R_mul_ofW hD i hu hv,
        map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm]

/-- `R_i` maps `H_{m_i}` into itself. -/
theorem isHomog_R (hD : D.Hyp) (i : ℕ) {x : FA K (Fin 3)} (hx : IsHomog x (D.m i)) :
    IsHomog (D.R i x) (D.m i) := by
  induction i generalizing x with
  | zero => rw [R_zero]; exact isHomog_hpart _ _
  | succ i ih =>
    refine IsHomog.induction hx (P := fun z => IsHomog (D.R (i + 1) z) (D.m (i + 1)))
      (by simpa using isHomog_zero (K := K) (σ := Fin 3) _) (fun a b ha hb => by
        rw [map_add]; exact isHomog_add ha hb) ?_
    intro w e hw
    have h1 : (tk (D.m i) w).toList.length = D.m i := length_tk (by rw [hw]; exact m_mono hD (by omega))
    have h2 : (dr (D.m i) w).toList.length = (D.q i - 1) * D.m i := by
      rw [length_dr, hw, m_succ_eq hD]; omega
    rw [map_smul, ← tk_mul_dr (D.m i) w, R_mul_ofW hD i h1 h2]
    refine isHomog_smul e ?_
    have := isHomog_mul (D.isHomog_c i (D.R i (ofW (tk (D.m i) w))))
      (isHomog_blk (D.R i) (fun _ hz => ih hz) (D.q i - 1) (isHomog_ofW_of (K := K) h2))
    rwa [← m_succ_eq hD] at this

theorem c_R_F (hD : D.Hyp) (i : ℕ) {s : FA K (Fin 3)} (hs : s ∈ D.F i) :
    D.c i (D.R i s) = 0 := by
  rw [c_def]
  exact cmap_eq_zero (Submodule.subset_span ⟨s, hs, rfl⟩) (isHomog_R hD i (hD.F_homog i s hs))

/-! ### Theorem 4 -/

/-- **Smoktunowicz, Theorem 4**, generator form: `R_L` kills `u s v` for `s ∈ F_i`, `i < L`,
`m_{i+1} ∣ |u|`, total length `m_L`. -/
theorem thm4 (hD : D.Hyp) (L : ℕ) : ∀ i < L, ∀ (u v : Wd), ∀ s ∈ D.F i,
    D.m (i + 1) ∣ u.toList.length → u.toList.length + D.m i + v.toList.length = D.m L →
    D.R L (ofW u * s * ofW v) = 0 := by
  induction L with
  | zero => intro i hi; omega
  | succ L ih =>
    intro i hi u v s hs hdvd hlen
    have hsH := hD.F_homog i s hs
    have hmL := m_pos hD L
    have hq := hD.q_ge L
    have hmsucc := m_succ_eq hD L
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · -- the generator sits inside one block of length `m_L`
      have hdvdL : D.m (i + 1) ∣ D.m L := m_dvd _ _ hi
      set t := u.toList.length / D.m L
      set ρ := u.toList.length % D.m L
      have hu_eq : u.toList.length = t * D.m L + ρ := by
        rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
      have hρlt : ρ < D.m L := Nat.mod_lt _ hmL
      have hρdvd : D.m (i + 1) ∣ ρ := by
        have := Nat.dvd_sub hdvd (hdvdL.mul_left t)
        rwa [show u.toList.length - t * D.m L = ρ by omega] at this
      have hmi := m_lt hD i
      have hmi0 := m_pos hD i
      have hroom : ρ + D.m i < D.m L := by
        have h1 : D.m (i + 1) ∣ D.m L - ρ := Nat.dvd_sub hdvdL hρdvd
        have h2 : D.m (i + 1) ≤ D.m L - ρ := Nat.le_of_dvd (by omega) h1
        omega
      have ht : t + 1 ≤ D.q L := by
        have : t * D.m L < D.q L * D.m L := by rw [← m_succ]; omega
        have := lt_of_mul_lt_mul_right this
        omega
      set u' := tk (t * D.m L) u
      set u'' := dr (t * D.m L) u
      set v' := tk (D.m L - ρ - D.m i) v
      set v'' := dr (D.m L - ρ - D.m i) v
      have hu' : u'.toList.length = t * D.m L := length_tk (by omega)
      have hu'' : u''.toList.length = ρ := by rw [length_dr]; omega
      have hvlen : v.toList.length = D.m (L + 1) - t * D.m L - ρ - D.m i := by omega
      have hv' : v'.toList.length = D.m L - ρ - D.m i := length_tk (by
        rw [hvlen, m_succ]
        have : (t + 1) * D.m L ≤ D.q L * D.m L := Nat.mul_le_mul_right _ ht
        rw [add_mul, one_mul] at this
        omega)
      have hv'' : v''.toList.length = (D.q L - (t + 1)) * D.m L := by
        rw [length_dr, hvlen, m_succ, Nat.sub_mul]
        have : (t + 1) * D.m L ≤ D.q L * D.m L := Nat.mul_le_mul_right _ ht
        rw [add_mul, one_mul] at this ⊢
        omega
      set x := ofW u'' * s * ofW v'
      have hx : IsHomog x (D.m L) := by
        have := isHomog_mul (isHomog_mul (isHomog_ofW_of (K := K) hu'') hsH)
          (isHomog_ofW_of (K := K) hv')
        rwa [show ρ + D.m i + (D.m L - ρ - D.m i) = D.m L by omega] at this
      have hRx : D.R L x = 0 := ih i hi u'' v' s hs (by rwa [hu'']) (by omega)
      have hsplit : ofW u * s * ofW v = ofW u' * x * ofW v'' := by
        calc ofW u * s * ofW v = ofW (u' * u'') * s * ofW (v' * v'') := by
              simp only [u', u'', v', v'', tk_mul_dr]
          _ = ofW u' * x * ofW v'' := by simp only [← ofW_mul, x, mul_assoc]
      rw [hsplit]
      rcases Nat.eq_zero_or_pos t with ht0 | ht0
      · -- `x` is the first block
        have hu'1 : u' = 1 := (fun h => FreeMonoid.ext (List.length_eq_zero_iff.mp h)) (by rw [hu', ht0, zero_mul])
        rw [hu'1, ofW_one, one_mul, R_mul hD L hx (isHomog_ofW_of (by rw [hv'', ht0])),
          hRx, map_zero, zero_mul]
      · -- `x` sits in a later block
        set Z := tk (D.m L) u'
        set u'r := dr (D.m L) u'
        have hZ : Z.toList.length = D.m L := length_tk (by rw [hu']; nlinarith)
        have hur : u'r.toList.length = (t - 1) * D.m L := by
          rw [length_dr, hu', Nat.sub_mul, one_mul]
        have hrest : IsHomog (ofW u'r * x * ofW v'') ((D.q L - 1) * D.m L) := by
          have := isHomog_mul (isHomog_mul (isHomog_ofW_of (K := K) hur) hx)
            (isHomog_ofW_of (K := K) hv'')
          convert this using 1
          rw [Nat.sub_mul, Nat.sub_mul, Nat.sub_mul, one_mul, add_mul, one_mul]
          have : (t + 1) * D.m L ≤ D.q L * D.m L := Nat.mul_le_mul_right _ ht
          have : 1 * D.m L ≤ t * D.m L := Nat.mul_le_mul_right _ ht0
          rw [add_mul] at *
          omega
        have hsplit2 : ofW u' * x * ofW v'' = ofW Z * (ofW u'r * x * ofW v'') := by
          rw [← tk_mul_dr (D.m L) u', ← ofW_mul]; simp only [mul_assoc]; rfl
        rw [hsplit2, R_mul hD L (isHomog_ofW_of hZ) hrest]
        have hk : D.q L - 1 = (t - 1) + (1 + (D.q L - (t + 1))) := by omega
        rw [hk, mul_assoc, blk_append (D.R L) (t - 1) _ (isHomog_ofW_of hur)
          (by
            have := isHomog_mul hx (isHomog_ofW_of (K := K) hv'')
            convert this using 1
            rw [add_mul, one_mul]),
          blk_append (D.R L) 1 _ (by simpa using hx) (isHomog_ofW_of hv'')]
        rw [show (1 : ℕ) = 0 + 1 from rfl, ← mul_one x,
          blk_mul (D.R L) hx (by
            have h1 : IsHomog (1 : FA K (Fin 3)) 0 := isHomog_ofW (K := K) (1 : Wd)
            simpa using h1), hRx]
        simp
    · -- `i = L`: the generator is `s v`
      have hu0 : u.toList.length = 0 := by
        have hle : u.toList.length < D.m (i + 1) := by omega
        exact Nat.eq_zero_of_dvd_of_lt hdvd hle
      have hu1 : u = 1 := (fun h => FreeMonoid.ext (List.length_eq_zero_iff.mp h)) hu0
      have hv : IsHomog (ofW v : FA K (Fin 3)) ((D.q i - 1) * D.m i) :=
        isHomog_ofW_of (by omega)
      rw [hu1, ofW_one, one_mul, R_mul hD i hsH hv, c_R_F hD i hs, zero_mul]

end Data

end R_100234

end DartLean
