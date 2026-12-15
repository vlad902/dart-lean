module

public import DartLean.Slop.Regular.RankFunction
public import DartLean.Slop.Regular.SmallCoefficientSubring
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

/-! # Rank separation on large idempotent cuts

An element far from a coefficient subring admits an idempotent cut on which every
sufficiently large subcut retains a fixed proportional separation. -/

namespace DartLean.PseudoRankFunction

universe u

variable {R : Type u} [Ring R] (N : PseudoRankFunction R)

open Cardinal in
/-- A packing larger than the coefficient subring contains an element far from every
coefficient. The argument also applies when the packing cardinal is singular. -/
theorem exists_rank_far_of_separated (A : Subring R) (E : Set R) (hcard : #A < #E)
    {r : ℝ} (hsep : E.Pairwise (fun x y => 2 * r ≤ N (x - y))) :
    ∃ x ∈ E, ∀ b ∈ A, r ≤ N (x - b) := by
  classical
  by_contra! h
  have hex (x : E) : ∃ b : A, N ((x : R) - b) < r := by
    obtain ⟨b, hb, hr⟩ := h x x.property
    exact ⟨⟨b, hb⟩, hr⟩
  choose b hb using hex
  have hinj : Function.Injective b := by
    intro x y heq
    by_contra hne
    have hr := hsep x.property y.property (fun e => hne (Subtype.ext e))
    have ht := N.sub_le_sub (x : R) (b x) y
    rw [N.sub_comm (b x) y, heq] at ht
    have hx := hb x
    rw [heq] at hx
    change 2 * r ≤ N ((x : R) - y) at hr
    linarith [hb y]
  exact hcard.not_ge (Cardinal.mk_le_of_injective hinj)

/-- The finite greedy test uses at most (L) additive updates when (Ldelta ge 1). -/
theorem exists_greedy_rank_word {ι : Type*} (v : ι → R) {L : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hL : 1 ≤ L * δ) :
    ∃ l : List ι, l.length ≤ L ∧ ∀ i, N ((l.map v).sum + v i) ≤ N (l.map v).sum + δ := by
  classical
  have go (n : ℕ) (a : R) (h : 1 - N a ≤ n * δ) :
      ∃ l : List ι, l.length ≤ n ∧
        ∀ i, N (a + (l.map v).sum + v i) ≤ N (a + (l.map v).sum) + δ := by
    induction n generalizing a with
    | zero =>
      refine ⟨[], Nat.le_refl _, fun i => ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      have h₁ := N.mul_le_left 1 (a + v i)
      rw [one_mul, N.map_one] at h₁
      simp only [Nat.cast_zero, zero_mul] at h
      linarith
    | succ n ih =>
      by_cases good : ∀ i, N (a + v i) ≤ N a + δ
      · exact ⟨[], Nat.zero_le _, by simpa using good⟩
      · push Not at good
        obtain ⟨j, hj⟩ := good
        rw [Nat.cast_succ, add_mul, one_mul] at h
        obtain ⟨l, hl, hh⟩ := ih (a + v j) (by linarith)
        exact ⟨j::l, Nat.succ_le_succ hl, by simpa only [List.map_cons, List.sum_cons, add_assoc] using hh⟩
  obtain ⟨l, hl, hgood⟩ := go L 0 (by simpa using hL)
  exact ⟨l, hl, by simpa using hgood⟩

/-- If no coefficient is within rank (2c) of (x), repeatedly remove large cuts
where a coefficient approximates (x). The leftover cut has rank at least (c). -/
theorem exists_separated_cut (A : Subring R) (x : R) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hfar : ∀ b ∈ A, 2 * c ≤ N (x - b)) :
    ∃ e ∈ A, IsIdempotentElem e ∧ c ≤ N e ∧
      ∀ f ∈ A, IsIdempotentElem f → e * f = f → f * e = f → η ≤ N f →
        ∀ b ∈ A, c * N f ≤ N ((x - b) * f) := by
  classical
  have terminal (n : ℕ) (e b : R) (heA : e ∈ A) (hbA : b ∈ A)
      (he : IsIdempotentElem e) (hbound : N e < n * η)
      (happrox : N (x * (1 - e) - b) ≤ c * (1 - N e)) :
      ∃ e ∈ A, IsIdempotentElem e ∧ c ≤ N e ∧
        ∀ f ∈ A, IsIdempotentElem f → e * f = f → f * e = f → η ≤ N f →
          ∀ b ∈ A, c * N f ≤ N ((x - b) * f) := by
    induction n generalizing e b with
    | zero => simp only [Nat.cast_zero, zero_mul] at hbound; exact ((N.nonneg e).not_gt hbound).elim
    | succ n ih =>
      by_cases good : ∀ f ∈ A, IsIdempotentElem f → e * f = f → f * e = f → η ≤ N f →
          ∀ a ∈ A, c * N f ≤ N ((x - a) * f)
      · refine ⟨e, heA, he, ?_, good⟩
        have hdist := N.add_le (x * e) (x * (1 - e) - b)
        rw [show x * e + (x * (1 - e) - b) = x - b by noncomm_ring] at hdist
        have he₁ : 0 ≤ N e := N.nonneg e
        have hxe := N.mul_le_right x e
        nlinarith [hfar b hbA, mul_nonneg hc he₁]
      · push Not at good
        obtain ⟨f, hfA, hf, hef, hfe, hfn, a, haA, ha⟩ := good
        have hed : IsIdempotentElem (e - f) := by
          change (e - f) * (e - f) = e - f
          rw [mul_sub, sub_mul, sub_mul, he.eq, hf.eq, hef, hfe]
          abel
        rw [Nat.cast_succ, add_mul, one_mul] at hbound
        have hr := N.sub_of_le hf he hfe hef
        refine ih (e - f) (b + a * f) (A.sub_mem heA hfA) (A.add_mem hbA (A.mul_mem haA hfA))
          hed (by rw [hr]; linarith) ?_
        calc
          N (x * (1 - (e - f)) - (b + a * f)) = N ((x * (1 - e) - b) + (x - a) * f) := by
            congr 1
            noncomm_ring
          _ ≤ N (x * (1 - e) - b) + N ((x - a) * f) := N.add_le _ _
          _ ≤ c * (1 - N (e - f)) := by rw [hr]; nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1/η)
  have hn' := (div_lt_iff₀ hη).mp hn
  refine terminal n 1 0 A.one_mem A.zero_mem IsIdempotentElem.one ?_ ?_
  · simpa only [N.map_one] using hn'
  · simp [N.map_one]

private theorem rank_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.add_le _ _).trans (add_le_add_right ih _)

/-- A finite family of maps into a separated cut yields a quantitative separation estimate
for at least one entry of every column difference on any coefficient idempotent. -/
theorem exists_bundle_entry_rank {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Subring R) {x e : R} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (heA : e ∈ A)
    (he : IsIdempotentElem e)
    (hsep : ∀ g ∈ A, IsIdempotentElem g → e * g = g → g * e = g → η ≤ N g →
      ∀ b ∈ A, c * N g ≤ N ((x - b) * g))
    (hreg : ∀ z ∈ A, ∃ y ∈ A, z * y * z = z)
    (w d : ι → R) (hwA : ∀ i, w i ∈ A) (hew : ∀ i, e * w i = w i)
    (hsum : ∑ i, d i * w i = 1) {f : R} (hfA : f ∈ A)
    (b : ι → R) (hbA : ∀ i, b i ∈ A) :
    ∃ i, (c/(Fintype.card ι : ℝ)) * (N f - (Fintype.card ι : ℝ) * η) ≤
      N ((x * w i - b i) * f) := by
  classical
  let s : ℝ := Fintype.card ι
  have hs : 0 < s := by dsimp [s]; exact_mod_cast (Fintype.card_pos (α := ι))
  have htotal : N f ≤ ∑ i, N (w i * f) := by
    have hh : f = ∑ i, d i * (w i * f) := by simp only [← mul_assoc, ← Finset.sum_mul, hsum, one_mul]
    conv_lhs => rw [hh]
    exact (N.rank_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => N.mul_le_right _ _))
  have hi : ∃ i, N f/s ≤ N (w i * f) := by
    by_contra! h
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, show (↑(Fintype.card ι) : ℝ) = s from rfl,
      mul_div_cancel₀ _ (ne_of_gt hs)] at hh
    exact (not_lt_of_ge htotal) hh
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  change (c/s) * (N f - s * η) ≤ _
  have hid : (c/s) * (N f - s * η) = c * (N f/s - η) := by field_simp
  rw [hid]
  by_cases hless : N f/s < η
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos_of_le hless.le)).trans (N.nonneg _)
  let z := w i * f
  have hzA : z ∈ A := A.mul_mem (hwA i) hfA
  have hez : e * z = z := by dsimp [z]; rw [← mul_assoc, hew]
  obtain ⟨y₀, hy₀A, hy₀⟩ := hreg z hzA
  let y := y₀ * e
  let g := z * y
  have hyA : y ∈ A := A.mul_mem hy₀A heA
  have hy : z * y * z = z := by dsimp [y]; rw [mul_assoc, mul_assoc y₀, hez, ← mul_assoc, hy₀]
  have hg : IsIdempotentElem g := by
    change z * y * (z * y) = z * y
    rw [← mul_assoc, hy]
  have heg : e * g = g := by dsimp [g]; rw [← mul_assoc, hez]
  have hge : g * e = g := by dsimp [g, y]; rw [mul_assoc, mul_assoc y₀, he.eq]
  have hgr : N g = N z := le_antisymm (N.mul_le_left z y) (hy ▸ N.mul_le_left (z * y) z)
  have hcut := hsep g (A.mul_mem hzA hyA) hg heg hge
    (by rw [hgr]; exact (not_lt.mp hless).trans hi)
    (b i * f * y) (A.mul_mem (A.mul_mem (hbA i) hfA) hyA)
  have hmul :
      ((x * w i - b i) * f) * y * g = (x - b i * f * y) * g := by
    rw [sub_mul, sub_mul, sub_mul, sub_mul, show x * w i * f * y * g = x * (g * g) by
      dsimp [g, z]; noncomm_ring, hg.eq]
  have hrank : N ((x - b i * f * y) * g) ≤ N ((x * w i - b i) * f) := by
    rw [← hmul]
    exact (N.mul_le_left _ _).trans (N.mul_le_left _ _)
  have hcut' : c * N z ≤ N ((x - b i * f * y) * g) := hgr ▸ hcut
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hη).trans hi) hc).trans (hcut'.trans hrank)

open Cardinal in
/-- A bundle with uniform entry separation over a small coefficient subring containing any
specified input set. The subring also supplies the inner inverses needed for kernel sections. -/
theorem exists_separated_bundle (hreg : IsVonNeumannRegular R) (S E : Set R)
    (hcard : max #S ℵ₀ < #E) {s : ℕ} (hs : 0 < s) {c η : ℝ} (hc : 0 ≤ c)
    (hη : 0 < η) (hsize : 1 / (s : ℝ) ≤ c)
    (hE : E.Pairwise (fun x y => 4 * c ≤ N (x - y)))
    (hwitness : ∀ e : R, IsIdempotentElem e → 1 / (s : ℝ) ≤ N e →
      ∃ w d : Fin s → R, (∀ i, e * w i = w i) ∧ ∑ i, d i * w i = 1) :
    ∃ (A : Subring R) (U : Fin s → R), S ⊆ A ∧ #A ≤ max #S ℵ₀ ∧
      (∀ m (X : Matrix (Fin m) (Fin m) R), (∀ i j, X i j ∈ A) →
        ∃ Y : Matrix (Fin m) (Fin m) R, (∀ i j, Y i j ∈ A) ∧ X * Y * X = X) ∧
      ∀ f ∈ A, ∀ b : Fin s → R, (∀ i, b i ∈ A) →
        ∃ i, (c / (s : ℝ)) * (N f - (s : ℝ) * η) ≤ N ((U i - b i) * f) := by
  classical
  have witnesses (e : R) : ∃ w d : Fin s → R,
      IsIdempotentElem e → 1 / (s : ℝ) ≤ N e →
        (∀ i, e * w i = w i) ∧ ∑ i, d i * w i = 1 := by
    by_cases h : IsIdempotentElem e ∧ 1 / (s : ℝ) ≤ N e
    · obtain ⟨w, d, hwd⟩ := hwitness e h.1 h.2
      exact ⟨w, d, fun _ _ => hwd⟩
    · exact ⟨0, 0, fun he hr => (h ⟨he, hr⟩).elim⟩
  choose w d hwd using witnesses
  let F (k : ℕ) (l : List R) : R :=
    if hk : k < s then w (l.headD 0) ⟨k, hk⟩
    else 0
  obtain ⟨A, hS, hA, hF, hmat⟩ := exists_small_subring_with_matrix_inverses hreg S F
  have hsep : E.Pairwise (fun x y => 2 * (2 * c) ≤ N (x - y)) := by
    intro x hx y hy hxy
    simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hE hx hy hxy
  obtain ⟨x, _, hx⟩ := N.exists_rank_far_of_separated A E (hA.trans_lt hcard) hsep
  obtain ⟨e, heA, he, her, hecut⟩ := N.exists_separated_cut A x hc hη hx
  obtain ⟨hew, hsum⟩ := hwd e he (hsize.trans her)
  have hwA (i : Fin s) : w e i ∈ A := by
    have h := hF i.val [e] (by simpa using heA)
    have hi : (⟨i.val, i.isLt⟩ : Fin s) = i := Fin.eta _ _
    simpa only [F, dite_eq_left i.isLt, List.headD_cons, hi] using h
  have hinv (z : R) (hz : z ∈ A) : ∃ y ∈ A, z * y * z = z := by
    let X : Matrix (Fin 1) (Fin 1) R := fun _ _ => z
    obtain ⟨Y, hy, h⟩ := hmat 1 X (fun _ _ => hz)
    refine ⟨Y 0 0, hy 0 0, ?_⟩
    have hh := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) h
    change (X * Y * X) 0 0 = X 0 0 at hh
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one] at hh
    exact hh
  refine ⟨A, fun i => x * w e i, hS, hA, hmat, fun f hf b hb => ?_⟩
  let : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  simpa only [Fintype.card_fin] using
    N.exists_bundle_entry_rank A hc hη.le heA he hecut hinv (w e) (d e) hwA hew hsum hf b hb

end DartLean.PseudoRankFunction
