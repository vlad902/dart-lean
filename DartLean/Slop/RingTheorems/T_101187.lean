module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101187` — ¬IBN ∧ left ACC annihilator ∧ left nonsingular ⟹ zero left socle

**Lemma S** (`T101187.not_P_89_left`).  Let `R` lack IBN and let `W` be a minimal left ideal
containing an idempotent `e ≠ 0`.  Then `R` fails ACC on left annihilators.  By
`NonIBNSocle.exists_seq` there are `wₖ ∈ W ∖ 0` and `aₖ` with `aₖ wₖ = wₖ` and `aₖ wⱼ = 0` for
`j < k`.  As `R wₖ = W ∋ e`, pick `rₖ wₖ = e` and put `cₖ = e rₖ aₖ ∈ eR`: then `cₖ wₖ = e` and
`cⱼ wₘ = 0` for `m < j`.  Gaussian elimination (`exists_elim`, induction on `k`: replace `x` by
`x - x' (cₖ x)`, using `e cₖ = cₖ`) gives `xₖ` with `cⱼ xₖ = 0` for `j < k` and `cₖ xₖ = e ≠ 0`.
So with `Tₙ = {x | cⱼ x = 0 for j < n}` the left annihilators `l(Tₙ)` strictly increase:
`cₙ ∈ l(Tₙ₊₁) ∖ l(Tₙ)`.  (No case split on `dim_{eRe} W` is needed; the finite-dimensional case is already inside
`exists_seq`.)

**Theorem.**  If `W = R x` is a minimal left ideal of a left nonsingular ring, `l(x)` is not
essential: `K ∩ l(x) = 0` for some `K ≠ 0`.  For `0 ≠ k ∈ K`, `k x ≠ 0`, so `R k x = W ∋ x` and
`x = r k x`.  Then `e = r k ∈ K` has `(1 - e) x = 0`, so `e - e² = e (1 - e) ∈ K ∩ l(x) = 0`:
`e` is a nonzero idempotent, and `R e` is minimal (`j ∈ R e ∖ 0` has `j x ≠ 0`, so `s j x = x` and
`s j - e ∈ K ∩ l(x) = 0`).  Lemma S applies to `R e`.

**Strengthening.**  Lemma S shows more than the rule: in a ring without IBN with ACC on left
annihilators every minimal left ideal `W` has `W² = 0` (a minimal left ideal with `W² ≠ 0` contains
a nonzero idempotent, Brauer).  That is not a DaRT-expressible conclusion.  The semiprime and left
Rickart forms of the rule are already derived by DaRT's engine; right nonsingular in place of left
nonsingular is not proved (the argument needs `l(x)` non-essential).

**Citation.**  None; the proof is this project's.
-/

namespace T101187

variable {R : Type u} [Ring R]

/-- **Gaussian elimination step** of Lemma S.  If `cⱼ wₘ = 0` for `m < j`, `cₘ wₘ = e` and
`e cⱼ = cⱼ`, then for `k ≤ m` some `x` has `cⱼ x = 0` for `j < k` and for `j > m`, and `cₘ x = e`. -/
theorem exists_elim {e : R} {c w : ℕ → R} (hec : ∀ j, e * c j = c j) (hcw : ∀ m, c m * w m = e)
    (hlow : ∀ j m, m < j → c j * w m = 0) :
    ∀ k m, k ≤ m → ∃ x : R, (∀ j, j < k → c j * x = 0) ∧ c m * x = e ∧
      ∀ j, m < j → c j * x = 0 := by
  intro k
  induction k with
  | zero => exact fun m _ => ⟨w m, fun j hj => absurd hj (Nat.not_lt_zero j), hcw m,
      fun j hj => hlow j m hj⟩
  | succ k ih =>
    intro m hkm
    obtain ⟨x, hx1, hx2, hx3⟩ := ih m (Nat.le_of_succ_le hkm)
    obtain ⟨x', hx1', hx2', hx3'⟩ := ih k le_rfl
    refine ⟨x - x' * (c k * x), fun j hj => ?_, ?_, fun j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [mul_sub, ← mul_assoc, hx1 j hj, hx1' j hj, zero_mul, sub_zero]
      · rw [mul_sub, ← mul_assoc, hx2', ← mul_assoc, hec, sub_self]
    · rw [mul_sub, ← mul_assoc, hx2, hx3' m hkm, zero_mul, sub_zero]
    · rw [mul_sub, ← mul_assoc, hx3 j hj, hx3' j (lt_of_le_of_lt (Nat.le_of_succ_le hkm) hj),
        zero_mul, sub_zero]

/-- A ring without IBN in which some minimal left ideal contains a nonzero idempotent
fails ACC on left annihilators. -/
theorem not_P_89_left {W : Ideal R} (hW : IsAtom W) {e : R} (heW : e ∈ W) (he : e * e = e)
    (he0 : e ≠ 0) (hnot : ¬ InvariantBasisNumber R) : ¬ P_89.left R := by
  obtain ⟨w, a, hwW, hw0, haw, hann⟩ := NonIBNSocle.exists_seq hW hnot
  have hspan : ∀ k, ∃ r : R, r * w k = e := by
    intro k
    have hle : Ideal.span {w k} ≤ W := (Ideal.span_singleton_le_iff_mem W).mpr (hwW k)
    have hne : Ideal.span {w k} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hw0 k
    have heq := (hW.le_iff_eq hne).mp hle
    exact Ideal.mem_span_singleton'.mp (heq ▸ heW)
  choose r hr using hspan
  set c : ℕ → R := fun k => e * r k * a k with hc
  have hec : ∀ j, e * c j = c j := fun j => by simp only [hc, ← mul_assoc, he]
  have hcw : ∀ m, c m * w m = e := fun m => by
    simp only [hc, mul_assoc, haw, hr, he]
  have hlow : ∀ j m, m < j → c j * w m = 0 := fun j m hmj => by
    simp only [hc, mul_assoc, hann m j hmj, mul_zero]
  intro h89
  let T : ℕ → Set R := fun n => {x | ∀ j, j < n → c j * x = 0}
  obtain ⟨n, hn⟩ := h89 (fun n => {b : R | ∀ x ∈ T n, b * x = 0}) (fun n => ⟨T n, rfl⟩)
    (fun n b hb x hx => hb x fun j hj => hx j (Nat.lt_succ_of_lt hj))
  have h1 : c n ∈ {b : R | ∀ x ∈ T (n + 1), b * x = 0} := fun x hx => hx n (Nat.lt_succ_self n)
  obtain ⟨x, hx1, hx2, -⟩ := exists_elim hec hcw hlow n n le_rfl
  exact he0 (hx2 ▸ hn h1 x hx1)

/-- In a left nonsingular ring a nonzero left socle contains a minimal left ideal `R e` with `e` a
nonzero idempotent. -/
theorem exists_isAtom_idempotent (hns : IsLeftNonsingular R) (hsoc : Ring.socle R ≠ ⊥) :
    ∃ e : R, e * e = e ∧ e ≠ 0 ∧ IsAtom (Ideal.span {e} : Ideal R) := by
  obtain ⟨W, hW⟩ := NonIBNSocle.exists_isAtom hsoc
  obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff W).mp hW.1
  -- every nonzero `y` with `y ≤ W` generates `W`
  have hgen : ∀ y ∈ W, y ≠ 0 → ∃ s : R, s * y = x := by
    intro y hyW hy0
    have hle : Ideal.span {y} ≤ W := (Ideal.span_singleton_le_iff_mem W).mpr hyW
    have hne : Ideal.span {y} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact Ideal.mem_span_singleton'.mp (((hW.le_iff_eq hne).mp hle) ▸ hxW)
  have hess : ¬ IsEssential (leftAnnihilator ({x} : Set R)) := fun h => hx0 (hns x h)
  simp only [IsEssential, not_forall] at hess
  obtain ⟨K, hK0, hK⟩ := hess
  rw [not_not] at hK
  have hdisj : ∀ z ∈ K, z * x = 0 → z = 0 := fun z hzK hzx => by
    have : z ∈ leftAnnihilator ({x} : Set R) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hzx, hzK⟩
    rwa [hK, Submodule.mem_bot] at this
  obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have hkx : k * x ≠ 0 := fun h => hk0 (hdisj k hkK h)
  obtain ⟨s, hs⟩ := hgen (k * x) (W.mul_mem_left k hxW) hkx
  obtain ⟨e, he_def⟩ : ∃ e, e = s * k := ⟨_, rfl⟩
  have heK : e ∈ K := he_def ▸ K.smul_mem s hkK
  have hex : e * x = x := by rw [he_def, mul_assoc, hs]
  have hidem : e * e = e := by
    have h0 : e - e * e = 0 := hdisj _ (K.sub_mem heK (K.smul_mem e heK)) (by
      rw [sub_mul, mul_assoc e e x, hex, hex, sub_self])
    exact (sub_eq_zero.mp h0).symm
  have he0 : e ≠ 0 := fun h => hx0 (by rw [← hex, h, zero_mul])
  refine ⟨e, hidem, he0, ⟨by rwa [Ne, Ideal.span_singleton_eq_bot], fun J hJ => ?_⟩⟩
  by_contra hJ0
  obtain ⟨j, hjJ, hj0⟩ := (Submodule.ne_bot_iff J).mp hJ0
  have hjK : j ∈ K := by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hjJ)
    exact K.smul_mem t heK
  have hjx : j * x ≠ 0 := fun h => hj0 (hdisj j hjK h)
  obtain ⟨u, hu⟩ := hgen (j * x) (W.mul_mem_left j hxW) hjx
  have hue : u * j = e := by
    have h0 : u * j - e = 0 := hdisj _ (K.sub_mem (K.smul_mem u hjK) heK) (by
      rw [sub_mul, mul_assoc, hu, hex, sub_self])
    exact sub_eq_zero.mp h0
  apply hJ.ne
  refine le_antisymm hJ.le ((Ideal.span_singleton_le_iff_mem J).mpr ?_)
  rw [← hue]
  exact J.mul_mem_left u hjJ

end T101187

/-- **T_101187** (DaRT sides `¬0:44 ∧ 2:89 ∧ 2:73 ⟹ ¬2:100`): *a ring without IBN, with ACC on left
annihilators and zero left singular ideal, has zero left socle.* -/
@[dart_ring_theorem]
theorem T_101187 {R : Type u} [Ring R] :
    ¬ P_44 R ∧ P_89.left R ∧ P_73.left R → ¬ P_100.left R := by
  rintro ⟨h44, h89, h73⟩ h100
  obtain ⟨e, he, he0, hat⟩ := T101187.exists_isAtom_idempotent h73 h100
  exact T101187.not_P_89_left hat (Ideal.mem_span_singleton_self e) he he0 h44 h89

/-- **T_101187, mirror** (DaRT sides `¬0:44 ∧ 3:89 ∧ 3:73 ⟹ ¬3:100`, the engine's reflection of
`T_101187`): *no IBN ∧ right ACC annihilator ∧ right nonsingular ⟹ zero right socle.* -/
theorem T_101187_right {R : Type u} [Ring R] :
    ¬ P_44 R ∧ P_89.right R ∧ P_73.right R → ¬ P_100.right R :=
  fun ⟨h44, h89, h73⟩ => T_101187 (R := Rᵐᵒᵖ)
    ⟨fun h => h44 (MulOpposite.invariantBasisNumber_iff.mp h), h89, h73⟩

end DartLean
