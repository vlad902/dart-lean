module

public import DartLean.Slop.Rings.R_100234.NilPolyRMaps
public import DartLean.Slop.Rings.R_100234.NilPolyCounting
public import DartLean.Slop.Rings.R_100234.NilPolyShuffle

@[expose] public section

/-!
# Smoktunowicz's Theorems 6 and 11, and Puczyłowski–Smoktunowicz Theorem 1.3

A. Smoktunowicz, *Polynomial rings over nil rings need not be nil*, J. Algebra **233** (2000)
427–436, §§2–4; E. R. Puczyłowski, A. Smoktunowicz, *A polynomial ring that is Jacobson
radical and not nil*, Israel J. Math. **124** (2001) 317–325, Theorem 1.3.

* `Str T s p` — Theorem 6's structure: after a shuffle `π`, `T` is the identity on the first
  `s` letters and a homogeneous map `h` on the last `p`:
  `T (π (U V)) = P_π (U · h V)`.  `str_blk`, `Data.str_R` establish it for block products and for
  every `R_i`, with Lemma 5's estimate in the form `2^{i+3} p_i + m_i ≤ 2^i m_i`.
* `Data.thm11` — for every `i` some `R_i (W n) ≠ 0`.
* `Data.thm13` — for every `k` some `W n` (`n` of total `m_k`) lies outside
  `P = ∑_i B_{m_{i+1}}(F_i)`.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA

variable {K : Type*} [Field K]

theorem W_zero : W K 0 = 1 := by
  have h : wordsOf 0 = {1} := by
    ext w
    rw [mem_wordsOf, Finset.mem_singleton]
    constructor
    · intro hw
      have := tot_cnt w
      rw [hw] at this
      exact (fun h => FreeMonoid.ext (List.length_eq_zero_iff.mp h)) (by simp [tot] at this; omega)
    · rintro rfl; funext i; simp [cnt]
  simp [W, h]
  rfl

theorem hpart_zero_ofW_one : hpart 0 (ofW 1 : FA K (Fin 3)) = 1 :=
  hpart_eq_self (isHomog_ofW_of (by simp))

theorem W_ne_zero {p : ℕ} {n : Fin 3 → ℤ} (hn : n ∈ T p) : W K n ≠ 0 := by
  intro h
  have := congrArg (fun z : FA K (Fin 3) => z.coeff (wordOf n)) h
  simp only [coeff_W, cnt_wordOf (mem_T.mp hn).1, ↓reduceIte] at this
  simp at this

/-! ### Theorem 6: structure of block products and of `R_i` -/

/-- Smoktunowicz's Theorem 6 structure for a linear map `T` on `H_{s+p}`. -/
def Str (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) (s p : ℕ) : Prop :=
  ∃ (π : Shuffle) (h : FA K (Fin 3) →ₗ[K] FA K (Fin 3)),
    (∀ x, IsHomog x p → IsHomog (h x) p) ∧
    ∀ U V : Wd, U.toList.length = s → V.toList.length = p → T (ofW (π.π (U * V))) = π.P K (ofW U * h (ofW V))

theorem str_blk {s p : ℕ} (T : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) (hT : Str T s p) :
    ∀ k, Str (blk (s + p) T k) (k * s) (k * p) := by
  obtain ⟨π', h', hh', hT'⟩ := hT
  intro k
  induction k with
  | zero =>
    refine ⟨Shuffle.id, hpart 0, fun x _ => by simpa using isHomog_hpart 0 x, ?_⟩
    intro U V hU hV
    simp only [zero_mul] at hU hV
    replace hU : U = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hU)
    replace hV : V = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hV)
    subst hU hV
    simp only [Shuffle.id_π, mul_one, Shuffle.P_id]
    rw [blk_zero_ofW_one, hpart_zero_ofW_one, ofW_one, mul_one]
  | succ k ih =>
    obtain ⟨πk, hk, hhk, hTk⟩ := ih
    refine ⟨Shuffle.pair s p (k * s) (k * p) π' πk,
      lin fun V => h' (ofW (tk p V)) * hk (ofW (dr p V)), ?_, ?_⟩
    · intro x hx
      refine IsHomog.induction hx (P := fun z => IsHomog (lin (K := K)
        (fun V => h' (ofW (tk p V)) * hk (ofW (dr p V))) z) ((k + 1) * p))
        (by simpa using isHomog_zero (K := K) (σ := Fin 3) _)
        (fun a b ha hb => by rw [map_add]; exact isHomog_add ha hb) ?_
      intro V c hV
      rw [lin_smul_ofW]
      refine isHomog_smul c ?_
      have h1 : (tk p V).toList.length = p := length_tk (by rw [hV]; nlinarith)
      have h2 : (dr p V).toList.length = k * p := by rw [length_dr, hV]; ring_nf; omega
      have := isHomog_mul (hh' _ (isHomog_ofW_of (K := K) h1)) (hhk _ (isHomog_ofW_of h2))
      rwa [show p + k * p = (k + 1) * p by ring] at this
    · intro U V hU hV
      have hU1 : (tk s U).toList.length = s := length_tk (by rw [hU]; nlinarith)
      have hU2 : (dr s U).toList.length = k * s := by rw [length_dr, hU]; ring_nf; omega
      have hV1 : (tk p V).toList.length = p := length_tk (by rw [hV]; nlinarith)
      have hV2 : (dr p V).toList.length = k * p := by rw [length_dr, hV]; ring_nf; omega
      have hUV : U * V = tk s U * dr s U * tk p V * dr p V := by
        conv_lhs => rw [← tk_mul_dr s U, ← tk_mul_dr p V]
        simp only [mul_assoc]
      rw [hUV, Shuffle.pair_π_mul π' πk hU1 hU2 hV1 hV2, lin_ofW,
        blk_ofW_mul T (by rw [π'.len, length_mul, hU1, hV1])
          (by rw [πk.len, length_mul, hU2, hV2]; ring),
        hT' _ _ hU1 hV1, hTk _ _ hU2 hV2]
      conv_rhs => rw [← tk_mul_dr s U, ← ofW_mul, ← mul_assoc]
      exact (Shuffle.P_pair π' πk hU1 hU2 (hh' _ (isHomog_ofW_of hV1))
        (hhk _ (isHomog_ofW_of hV2))).symm

namespace Data

variable {D : Data K}

/-- Hypotheses making Lemma 5 and Theorem 10 applicable. -/
structure Hyp2 (D : Data K) : Prop extends D.Hyp where
  m0_ge : 1000 ≤ D.m0
  q_big : ∀ i, 16 * 2 ^ i + 2 ≤ D.q i
  card_F : ∀ i, (D.F i).card < (D.m i / 40) ^ 2

theorem lemma5_step {X q p m : ℕ} (hq : 14 * X + 2 ≤ q) (h : 8 * X * p + m ≤ X * m) :
    8 * (2 * X) * ((q - 1) * p + m) + q * m ≤ 2 * X * (q * m) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : 16 * X * r * p ≤ 2 * r * (X * m - m) := by
    have : 8 * X * p ≤ X * m - m := by omega
    calc 16 * X * r * p = 2 * r * (8 * X * p) := by ring
      _ ≤ 2 * r * (X * m - m) := Nat.mul_le_mul_left _ this
  have hXm : m ≤ X * m := le_trans (Nat.le_add_left _ _) h
  zify [hXm] at h2 ⊢
  nlinarith

/-- **Theorem 6 for `R_i`, with Lemma 5.** -/
theorem str_R (hD : D.Hyp2) (i : ℕ) : ∃ s p : ℕ, s + p = D.m i ∧
    2 ^ (i + 3) * p + D.m i ≤ 2 ^ i * D.m i ∧ Str (D.R i) s p := by
  induction i with
  | zero =>
    refine ⟨D.m0, 0, rfl, by simp [m], Shuffle.id, hpart 0,
      fun x _ => by simpa using isHomog_hpart 0 x, ?_⟩
    intro U V hU hV
    replace hV : V = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hV)
    subst hV
    simp only [Shuffle.id_π, mul_one, Shuffle.P_id, R_zero]
    rw [hpart_zero_ofW_one, mul_one, hpart_eq_self (isHomog_ofW_of hU)]
  | succ i ih =>
    obtain ⟨s, p, hsp, hinv, hstr⟩ := ih
    have hq := hD.q_ge i
    set k := D.q i - 1 with hk
    obtain ⟨πk, hk', hhk, hTk⟩ := str_blk (D.R i) hstr k
    rw [hsp] at hTk
    refine ⟨k * s, k * p + D.m i, ?_, ?_, Shuffle.rot (k * s) (k * p) (D.m i) πk,
      lin fun V => hk' (ofW (tk (k * p) V)) * D.c i (D.R i (ofW (dr (k * p) V))), ?_, ?_⟩
    · rw [m_succ_eq hD.toHyp, ← hsp]; ring
    · rw [m_succ, show 2 ^ (i + 1 + 3) = 8 * (2 * 2 ^ i) by ring,
        show 2 ^ (i + 1) = 2 * 2 ^ i by ring]
      have := lemma5_step (X := 2 ^ i) (q := D.q i) (p := p) (m := D.m i)
        (by have := hD.q_big i; omega)
        (by rw [show 2 ^ (i + 3) = 8 * 2 ^ i by ring] at hinv; exact hinv)
      rwa [← hk] at this
    · intro x hx
      refine IsHomog.induction hx (P := fun z => IsHomog (lin (K := K)
        (fun V => hk' (ofW (tk (k * p) V)) * D.c i (D.R i (ofW (dr (k * p) V)))) z)
        (k * p + D.m i))
        (by simpa using isHomog_zero (K := K) (σ := Fin 3) _)
        (fun a b ha hb => by rw [map_add]; exact isHomog_add ha hb) ?_
      intro V c hV
      rw [lin_smul_ofW]
      refine isHomog_smul c ?_
      have h1 : (tk (k * p) V).toList.length = k * p := length_tk (by omega)
      exact isHomog_mul (hhk _ (isHomog_ofW_of (K := K) h1)) (D.isHomog_c i _)
    · intro U V hU hV
      have hV1 : (tk (k * p) V).toList.length = k * p := length_tk (by omega)
      have hV2 : (dr (k * p) V).toList.length = D.m i := by rw [length_dr]; omega
      have hUV : U * V = U * tk (k * p) V * dr (k * p) V := by
        rw [mul_assoc, tk_mul_dr]
      rw [hUV, Shuffle.rot_π_mul πk hU hV1 hV2, lin_ofW,
        R_mul_ofW hD.toHyp i hV2 (by rw [πk.len, length_mul, hU, hV1, ← hk, ← hsp]; ring),
        hTk _ _ hU hV1, ← mul_assoc]
      exact (Shuffle.P_rot πk hU (hhk _ (isHomog_ofW_of hV1)) (D.isHomog_c i _)).symm

/-! ### Theorem 11 -/

theorem blk_W_expand (Tm : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) (M k : ℕ) (n : Fin 3 → ℤ)
    (hn : tot n = M + k * M) :
    blk M Tm (k + 1) (W K n) = ∑ a ∈ T M, Tm (W K a) * blk M Tm k (W K (n - a)) := by
  rw [W_split M (k * M) n (by rw [hn]; push_cast; ring), map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine blk_mul Tm (isHomog_W (mem_T.mp ha).2) (isHomog_W ?_)
  rw [tot_sub, hn, (mem_T.mp ha).2]; push_cast; ring

theorem blk_kills (Tm : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) (M : ℕ) :
    ∀ k, (∀ b ∈ T (k * M), blk M Tm k (W K b) = 0) →
      k = 0 ∨ ∀ a ∈ T M, Tm (W K a) = 0 := by
  intro k
  induction k with
  | zero => intro _; exact Or.inl rfl
  | succ k ih =>
    intro hk
    right
    have := lemma9 M (k * M) Tm (blk M Tm k) fun n hn => by
      rw [← blk_W_expand Tm M k n hn]
      by_cases hm : n ∈ T ((k + 1) * M)
      · exact hk n hm
      · rw [W_eq_zero_of_notMem_T (q := (k + 1) * M) (by rw [hn]; push_cast; ring) hm, map_zero]
    rcases this with h | h
    · exact h
    · rcases ih h with rfl | h'
      · exfalso
        have h0 := h 0 (mem_T.mpr ⟨fun _ => le_rfl, by simp [tot]⟩)
        rw [W_zero, ← ofW_one, blk_zero_ofW_one] at h0
        exact one_ne_zero h0
      · exact h'

/-- The word-level map `U V ↦ U h(V)` of Theorem 6. -/
noncomputable def gOf (s : ℕ) (h : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) :
    FA K (Fin 3) →ₗ[K] FA K (Fin 3) :=
  lin fun w => ofW (tk s w) * h (ofW (dr s w))

theorem gOf_ofW_mul {s : ℕ} (h : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) {u v : Wd}
    (hu : u.toList.length = s) : gOf s h (ofW u * ofW v) = ofW u * h (ofW v) := by
  rw [ofW_mul, gOf, lin_ofW, tk_mul hu, dr_mul hu]

/-- **Smoktunowicz, Theorem 11.** -/
theorem thm11 (hD : D.Hyp2) : ∀ i, ∃ n ∈ T (D.m i), D.R i (W K n) ≠ 0 := by
  classical
  intro i
  induction i with
  | zero =>
    refine ⟨![(D.m0 : ℤ), 0, 0], mem_T.mpr ⟨fun j => by fin_cases j <;> simp, by simp [tot, m]⟩,
      ?_⟩
    rw [R_zero, hpart_eq_self (isHomog_W (by simp [tot]))]
    exact W_ne_zero (p := D.m0) (mem_T.mpr ⟨fun j => by fin_cases j <;> simp, by simp [tot]⟩)
  | succ i ih =>
    obtain ⟨n0, hn0, hRn0⟩ := ih
    by_contra hcon
    push Not at hcon
    have hq := hD.q_ge i
    have h9 := lemma9 (D.m i) ((D.q i - 1) * D.m i) (D.c i ∘ₗ D.R i)
      (blk (D.m i) (D.R i) (D.q i - 1)) fun n hn => by
        have hexp : D.R (i + 1) (W K n) =
            ∑ a ∈ T (D.m i), (D.c i ∘ₗ D.R i) (W K a) *
              blk (D.m i) (D.R i) (D.q i - 1) (W K (n - a)) := by
          rw [W_split (D.m i) ((D.q i - 1) * D.m i) n hn, map_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          refine R_mul hD.toHyp i (isHomog_W (mem_T.mp ha).2) (isHomog_W ?_)
          rw [tot_sub, hn, (mem_T.mp ha).2]; push_cast; ring
        rw [← hexp]
        by_cases hm : n ∈ T (D.m (i + 1))
        · exact hcon n hm
        · rw [W_eq_zero_of_notMem_T (q := D.m (i + 1))
            (by rw [hn, m_succ_eq hD.toHyp]; push_cast; ring) hm, map_zero]
    rcases h9 with hc | hb
    · -- all `c_i R_i (W a)` vanish: the `R_i (W a)` span a space of dimension `≤ |F_i|`
      obtain ⟨s, p, hsp, hinv, π, h, hh, hstr⟩ := str_R hD i
      set g := gOf s h
      have hPg : ∀ x, IsHomog x (D.m i) → D.R i (π.P K x) = π.P K (g x) := by
        intro x hx
        refine IsHomog.induction hx (P := fun z => D.R i (π.P K z) = π.P K (g z)) (by simp)
          (fun a b ha hb => by simp only [map_add, ha, hb]) ?_
        intro w e hw
        have h1 : (tk s w).toList.length = s := length_tk (by omega)
        have h2 : (dr s w).toList.length = p := by rw [length_dr]; omega
        rw [map_smul, map_smul, map_smul, map_smul, ← tk_mul_dr s w, Shuffle.P_ofW,
          hstr _ _ h1 h2, ← ofW_mul, gOf_ofW_mul h h1]
      have hRW : ∀ a ∈ T (D.m i), D.R i (W K a) = π.P K (g (W K a)) := by
        intro a ha
        rw [← hPg _ (isHomog_W (mem_T.mp ha).2), Shuffle.P_W]
      set U := Submodule.span K ((D.R i) '' (D.F i : Set (FA K (Fin 3))))
      have hmemU : ∀ a ∈ T (D.m i), D.R i (W K a) ∈ U := by
        intro a ha
        have hc' := hc a ha
        rw [LinearMap.comp_apply, c_def] at hc'
        exact mem_of_cmap_eq_zero (isHomog_R hD.toHyp i (isHomog_W (mem_T.mp ha).2)) hc'
      have hTsp : T (p + s) = T (D.m i) := by rw [← hsp, add_comm]
      have hdim : Module.finrank K (Submodule.span K ((fun n => g (W K n)) ''
          (T (p + s) : Set _))) < ((p + s) / 40) ^ 2 := by
        rw [hTsp, show p + s = D.m i by omega]
        set G := Submodule.span K ((fun n => g (W K n)) '' (T (D.m i) : Set _))
        have hfinG : FiniteDimensional K G :=
          FiniteDimensional.span_of_finite K ((T (D.m i)).finite_toSet.image _)
        have e := Submodule.equivMapOfInjective (π.P K) (Shuffle.P_injective π) G
        have hle : G.map (π.P K) ≤ U := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          rw [← hRW a ha]
          exact hmemU a ha
        have hfinU : FiniteDimensional K U :=
          FiniteDimensional.span_of_finite K ((D.F i).finite_toSet.image _)
        calc Module.finrank K G = Module.finrank K (G.map (π.P K)) := e.finrank_eq
          _ ≤ Module.finrank K U := Submodule.finrank_mono hle
          _ ≤ ((D.F i).image (D.R i)).card := by
              have := finrank_span_finset_le_card (R := K) ((D.F i).image (D.R i))
              rwa [Finset.coe_image] at this
          _ ≤ (D.F i).card := Finset.card_image_le
          _ < (D.m i / 40) ^ 2 := hD.card_F i
      have hm1000 : 1000 ≤ D.m i :=
        le_trans hD.m0_ge (m_mono hD.toHyp (Nat.zero_le i))
      have h6 : 6 * p < p + s := by
        have : 8 * p < D.m i := by
          have h2 : 2 ^ (i + 3) * p + D.m i ≤ 2 ^ i * D.m i := hinv
          rw [pow_add] at h2
          have hX : 0 < 2 ^ i := by positivity
          nlinarith [m_pos hD.toHyp i]
        omega
      have hzero := thm10 p s h6 (by omega) h g (fun u v hu _ => gOf_ofW_mul h hu) hdim
      rw [hTsp] at hzero
      exact hRn0 (by rw [hRW n0 hn0, hzero n0 hn0, map_zero])
    · rcases blk_kills (D.R i) (D.m i) (D.q i - 1) hb with h0 | hk
      · omega
      · exact hRn0 (hk n0 hn0)

/-! ### Puczyłowski–Smoktunowicz Theorem 1.3 -/

variable (D) in
/-- Generators `u s v` (`s ∈ F_i`, `m_{i+1} ∣ |u|`) of the right ideals `B_{m_{i+1}}(F_i)`,
for indices `i` satisfying `I`. -/
def gens (I : ℕ → Prop) : Set (FA K (Fin 3)) :=
  {x | ∃ i, I i ∧ ∃ (u v : Wd), ∃ s ∈ D.F i, D.m (i + 1) ∣ u.toList.length ∧ x = ofW u * s * ofW v}

variable (D) in
/-- `P = ∑_i B_{m_{i+1}}(F_i)`. -/
noncomputable def Ps : Submodule K (FA K (Fin 3)) := Submodule.span K (D.gens fun _ => True)

theorem span_gens_mul {I : ℕ → Prop} {x : FA K (Fin 3)}
    (hx : x ∈ Submodule.span K (D.gens I)) (y : FA K (Fin 3)) :
    x * y ∈ Submodule.span K (D.gens I) := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, hi, u, v, s, hs, hdvd, rfl⟩ := hg
    rw [eq_sum_ofW y, Finset.mul_sum]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [mul_smul_comm, mul_assoc, ofW_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, u, v * w, s, hs, hdvd, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem hpart_of_isHomog_ne {x : FA K (Fin 3)} {a d : ℕ} (hx : IsHomog x a) (h : a ≠ d) :
    hpart d x = 0 :=
  hpart_eq_zero_iff.mpr fun w hw hlen => h ((hx w hw).symm.trans hlen)

theorem isHomog_gen (hD : D.Hyp) {i : ℕ} {u v : Wd} {s : FA K (Fin 3)} (hs : s ∈ D.F i) :
    IsHomog (ofW u * s * ofW v) (u.toList.length + D.m i + v.toList.length) :=
  isHomog_mul (isHomog_mul (isHomog_ofW u) (hD.F_homog i s hs)) (isHomog_ofW v)

theorem hpart_mem_Q (hD : D.Hyp) (k : ℕ) {x : FA K (Fin 3)} (hx : x ∈ D.Ps) :
    hpart (D.m k) x ∈ Submodule.span K (D.gens (· < k + 1)) := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, -, u, v, s, hs, hdvd, rfl⟩ := hg
    by_cases hd : u.toList.length + D.m i + v.toList.length = D.m k
    · rw [hpart_eq_self (hd ▸ isHomog_gen hD hs)]
      have hik : i < k + 1 := by
        by_contra hik
        have := m_strictMono hD (show k < i by omega)
        omega
      exact Submodule.subset_span ⟨i, hik, u, v, s, hs, hdvd, rfl⟩
    · rw [hpart_of_isHomog_ne (isHomog_gen hD hs) hd]; exact Submodule.zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- Linear form of Theorem 4. -/
theorem R_hpart_Q (hD : D.Hyp) (L : ℕ) {x : FA K (Fin 3)}
    (hx : x ∈ Submodule.span K (D.gens (· < L))) : D.R L (hpart (D.m L) x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, hi, u, v, s, hs, hdvd, rfl⟩ := hg
    by_cases hd : u.toList.length + D.m i + v.toList.length = D.m L
    · rw [hpart_eq_self (hd ▸ isHomog_gen hD hs)]
      exact thm4 hD L i hi u v s hs hdvd hd
    · rw [hpart_of_isHomog_ne (isHomog_gen hD hs) hd, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]

/-- **Puczyłowski–Smoktunowicz, Theorem 1.3.** -/
theorem thm13 (hD : D.Hyp2) (k : ℕ) : ∃ n ∈ T (D.m k), W K n ∉ D.Ps := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hRp⟩ := thm11 hD (k + 1)
  apply hRp
  have hq := hD.q_ge k
  have hmem : W K p ∈ Submodule.span K (D.gens (· < k + 1)) := by
    rw [W_split (D.m k) ((D.q k - 1) * D.m k) p (by
      rw [(mem_T.mp hp).2, m_succ_eq hD.toHyp]; push_cast; ring)]
    refine Submodule.sum_mem _ fun n hn => span_gens_mul ?_ _
    have := hpart_mem_Q hD.toHyp k (hcon n hn)
    rwa [hpart_eq_self (isHomog_W (mem_T.mp hn).2)] at this
  have := R_hpart_Q hD.toHyp (k + 1) hmem
  rwa [hpart_eq_self (isHomog_W (mem_T.mp hp).2)] at this

end Data

end R_100234

end DartLean
