module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Rings.R_181.Properties

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # `RING_000181 = lim T_{2^n}(ℚ)` is semi-Noetherian (`PROP_000176`), on both sides

Every nonzero left ideal `N` has a maximal proper sub-left-ideal.  For an entry `(x, y)` of a
level-`m` representative put its *depth* `rk y - rk x ≥ 0`; doubling preserves depths.  Let `δ` be
the least depth of a nonzero entry of (a representative of) an element of `N`, attained by `z₀`
at `(k₀, c₀)` on level `m₀`.  Following `(k₀, c₀)` up the tower in the block `0`
(`up`, `ent`), the entry `φ(z)` of `z` at this position is well defined (`ent_triHom`).  For
`z ∈ N` and any `r`, only `l = k₀` contributes to `(r z)_{k₀ c₀} = ∑_l r_{k₀ l} z_{l c₀}`
(`r` is upper triangular, and `z` has no nonzero entry of depth `< δ`), so
`φ(r z) = r_{k₀ k₀} φ(z)` (`ent_mul`).  Hence `ker φ ∩ N` is a sub-left-ideal, proper since
`φ(z₀) ≠ 0`, and maximal: if `z' ∈ M' ∖ ker φ` then every `z ∈ N` is
`(φ z / φ z') z' + (an element of ker φ ∩ N)`.

(This is the elementary core of the argument that `N ≠ NJ`; no `Rad N = NJ` is needed.)
The right side follows from the involution. -/

namespace R_181

/-- Follow an index up the tower in block `0`. -/
def up {m : ℕ} (x : I m) {M : ℕ} (h : m ≤ M) : I M :=
  Nat.leRecOn (motive := fun k => I k) h (fun {_} y => (y, 0)) x

theorem up_self {m : ℕ} (x : I m) (h : m ≤ m) : up x h = x := Nat.leRecOn_self _

theorem up_succ {m M : ℕ} (x : I m) (h1 : m ≤ M) (h2 : m ≤ M + 1) :
    up x h2 = ((up x h1, 0) : I (M + 1)) := Nat.leRecOn_succ h1 _

theorem rk_up {m : ℕ} (x : I m) : ∀ M (h : m ≤ M), rk M (up x h) = rk m x := by
  intro M h
  induction M, h using Nat.le_induction with
  | base => rw [up_self]
  | succ M hM ih => rw [up_succ x hM, rk_succ]; simp [ih]

theorem up_trans {m n : ℕ} (x : I m) (h1 : m ≤ n) :
    ∀ M (h2 : n ≤ M), up (up x h1) h2 = up x (h1.trans h2) := by
  intro M h2
  induction M, h2 using Nat.le_induction with
  | base => rw [up_self]
  | succ M hM ih => rw [up_succ _ hM, up_succ _ (h1.trans hM), ih]

theorem triHom_up {m : ℕ} (A : Tri m) (x y : I m) :
    ∀ M (h : m ≤ M), ((triHom m M h A : Tri M) : Mat M) (up x h) (up y h) = (A : Mat m) x y := by
  intro M h
  induction M, h using Nat.le_induction with
  | base =>
    rw [up_self, up_self]
    simp [triHom, tower_self]
  | succ M hM ih =>
    rw [R_181.triHom_succ m M hM, up_succ x hM, up_succ y hM]
    change dbl M ((triHom m M hM A : Tri M) : Mat M) (up x hM, 0) (up y hM, 0) = _
    rw [dbl_apply]
    exact ih

variable (N : Ideal R_181)

/-- Depth `d` occurs in `N`. -/
def Occurs (d : ℕ) : Prop :=
  ∃ z ∈ N, ∃ (m : ℕ) (B : Tri m), z = R_181.ι m B ∧ ∃ x y, (B : Mat m) x y ≠ 0 ∧ rk m y = rk m x + d

theorem exists_occurs (hN : N ≠ ⊥) : ∃ d, Occurs N d := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨m, B, rfl⟩ := R_181.exists_ι z
  have hB : (B : Mat m) ≠ 0 := by
    intro h; apply hz0; rw [show B = 0 from Subtype.ext h, map_zero]
  obtain ⟨x, y, hxy⟩ : ∃ x y, (B : Mat m) x y ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hB (Matrix.ext hcon)
  have hle : rk m x ≤ rk m y := by
    by_contra hlt; exact hxy (mem_UT.mp B.property x y (by omega))
  exact ⟨rk m y - rk m x, _, hz, m, B, rfl, x, y, hxy, by omega⟩

/-- No entry of an element of `N` has depth below the minimal one. -/
theorem entry_eq_zero {d₀ : ℕ} (hmin : ∀ d < d₀, ¬ Occurs N d) {m : ℕ} {B : Tri m}
    (hB : R_181.ι m B ∈ N) (x y : I m) (h : rk m y < rk m x + d₀) : (B : Mat m) x y = 0 := by
  by_contra hne
  have hle : rk m x ≤ rk m y := by
    by_contra hlt; exact hne (mem_UT.mp B.property x y (by omega))
  exact hmin (rk m y - rk m x) (by omega) ⟨_, hB, m, B, rfl, x, y, hne, by omega⟩

end R_181

open R_181 in
/-- **`RING_000181` is left semi-Noetherian** (`PROP_000176`, DART side `2`). -/
@[dart_ring_property]
theorem P_176_left_R_181 : P_176.left R_181 := by
  intro N hN
  classical
  have hex := exists_occurs N hN
  set d₀ := Nat.find hex with hd₀
  have hmin : ∀ d < d₀, ¬ Occurs N d := fun d hd => Nat.find_min hex hd
  obtain ⟨z₀, hz₀, m₀, B₀, rfl, k₀, c₀, hB₀, hkc⟩ := Nat.find_spec hex
  -- The entry at the followed position, on levels `≥ m₀`.
  let ent : ∀ m, m₀ ≤ m → Tri m → ℚ := fun m h B => (B : Mat m) (up k₀ h) (up c₀ h)
  have ent_triHom : ∀ m (h : m₀ ≤ m) M (hmM : m ≤ M) (B : Tri m),
      ent M (h.trans hmM) (triHom m M hmM B) = ent m h B := by
    intro m h M hmM B
    simp only [ent]
    rw [← up_trans k₀ h M hmM, ← up_trans c₀ h M hmM, triHom_up]
  have ent_indep : ∀ m (h : m₀ ≤ m) (B : Tri m) m' (h' : m₀ ≤ m') (B' : Tri m'),
      R_181.ι m B = R_181.ι m' B' → ent m h B = ent m' h' B' := by
    intro m h B m' h' B' heq
    have hM1 : m ≤ max m m' := le_max_left _ _
    have hM2 : m' ≤ max m m' := le_max_right _ _
    rw [← ent_triHom m h _ hM1, ← ent_triHom m' h' _ hM2]
    have : triHom m _ hM1 B = triHom m' _ hM2 B' := R_181.ι_injective _ (by
      rw [R_181.ι_triHom, R_181.ι_triHom, heq])
    rw [this]
  -- The functional `φ`.
  let rep : ∀ z : R_181, ∃ m, m₀ ≤ m ∧ ∃ B : Tri m, z = R_181.ι m B :=
    fun z => R_181.exists_level_ge z m₀
  let φ : R_181 → ℚ := fun z => ent _ (rep z).choose_spec.1 (rep z).choose_spec.2.choose
  have φ_eq : ∀ z m (h : m₀ ≤ m) (B : Tri m), z = R_181.ι m B → φ z = ent m h B := by
    intro z m h B hz
    exact ent_indep _ _ _ _ _ _ ((rep z).choose_spec.2.choose_spec.symm.trans hz)
  -- Two elements at a common level `≥ m₀`.
  have common : ∀ z w : R_181, ∃ m, m₀ ≤ m ∧ ∃ A B : Tri m, z = R_181.ι m A ∧ w = R_181.ι m B := by
    intro z w
    obtain ⟨m, hm, A, rfl⟩ := R_181.exists_level_ge z m₀
    obtain ⟨m', hm', B, rfl⟩ := R_181.exists_level_ge w m
    exact ⟨m', hm.trans hm', triHom m m' hm' A, B, (R_181.ι_triHom _ _ _ _).symm, rfl⟩
  have φ_add : ∀ z w, φ (z + w) = φ z + φ w := by
    intro z w
    obtain ⟨m, hm, A, B, rfl, rfl⟩ := common z w
    rw [φ_eq _ m hm A rfl, φ_eq _ m hm B rfl, ← map_add, φ_eq _ m hm (A + B) rfl]
    rfl
  have hrk : ∀ m (h : m₀ ≤ m), rk m (up c₀ h) = rk m (up k₀ h) + d₀ := by
    intro m h; rw [rk_up, rk_up]; exact hkc
  -- `φ(r z) = r_{k₀ k₀} φ(z)` for `z ∈ N`.
  have ent_mul : ∀ m (h : m₀ ≤ m) (A B : Tri m), R_181.ι m B ∈ N →
      ent m h (A * B) = (A : Mat m) (up k₀ h) (up k₀ h) * ent m h B := by
    intro m h A B hB
    simp only [ent]
    change ((A : Mat m) * (B : Mat m)) _ _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (up k₀ h)]
    · intro l _ hl
      rcases lt_or_gt_of_ne (fun he => hl (rk_injective m he)) with hlt | hgt
      · rw [mem_UT.mp A.property _ _ hlt, zero_mul]
      · rw [entry_eq_zero N hmin hB l _ (by rw [hrk m h]; omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- The maximal sub-left-ideal `M = N ∩ ker φ`.
  let M : Ideal R_181 :=
    { carrier := {z | z ∈ N ∧ φ z = 0}
      add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1, by rw [φ_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨N.zero_mem, by
        rw [φ_eq 0 m₀ le_rfl 0 (map_zero _).symm]; simp [ent]⟩
      smul_mem' := fun r z hz => by
        refine ⟨N.smul_mem r hz.1, ?_⟩
        obtain ⟨m, hm, A, B, rfl, rfl⟩ := common r z
        rw [smul_eq_mul, ← map_mul, φ_eq _ m hm _ rfl, ent_mul m hm A B hz.1,
          ← φ_eq _ m hm B rfl, hz.2, mul_zero] }
  have hφz₀ : φ (R_181.ι m₀ B₀) ≠ 0 := by
    rw [φ_eq _ m₀ le_rfl B₀ rfl]
    simp only [ent, up_self]; exact hB₀
  refine ⟨M, fun z hz => hz.1, fun h => hφz₀ ?_, fun M' hM1 hM2 => ?_⟩
  · have : R_181.ι m₀ B₀ ∈ M := h ▸ hz₀
    exact this.2
  by_cases hle : M' ≤ M
  · exact Or.inl (le_antisymm hle hM1)
  right
  obtain ⟨z', hz'M', hz'M⟩ := Set.not_subset.mp hle
  have hz'N : z' ∈ N := hM2 hz'M'
  have hφz' : φ z' ≠ 0 := fun h0 => hz'M ⟨hz'N, h0⟩
  refine le_antisymm hM2 fun z hz => ?_
  -- `z - c z' ∈ M` with `c = φ z / φ z'`.
  obtain ⟨m, hm, A, B, rfl, rfl⟩ := common z z'
  set c : ℚ := φ (R_181.ι m A) / φ (R_181.ι m B)
  have hsc : R_181.ι m (algebraMap ℚ (Tri m) c) * R_181.ι m B ∈ M' :=
    M'.smul_mem _ hz'M'
  have hdiff : R_181.ι m A - R_181.ι m (algebraMap ℚ (Tri m) c) * R_181.ι m B ∈ M := by
    refine ⟨N.sub_mem hz (N.smul_mem _ hz'N), ?_⟩
    rw [← map_mul, ← map_sub, φ_eq _ m hm _ rfl]
    simp only [ent] at *
    change (A : Mat m) _ _ - ((algebraMap ℚ (Tri m) c : Tri m) * B : Tri m).val _ _ = 0
    have hmul := ent_mul m hm (algebraMap ℚ (Tri m) c) B hz'N
    simp only [ent] at hmul
    rw [hmul]
    have hA := φ_eq _ m hm A rfl
    have hB := φ_eq _ m hm B rfl
    simp only [ent] at hA hB
    rw [← hA, ← hB]
    have hdiag : ((algebraMap ℚ (Tri m) c : Tri m) : Mat m) (up k₀ hm) (up k₀ hm) = c := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hdiag]
    change φ _ - φ _ / φ _ * φ _ = 0
    rw [div_mul_cancel₀ _ hφz', sub_self]
  have := M'.add_mem (hM1 hdiff) hsc
  rwa [sub_add_cancel] at this

/-- **`RING_000181` is right semi-Noetherian** (`PROP_000176`, DART side `3`), via the
involution. -/
@[dart_ring_property]
theorem P_176_right_R_181 : P_176.right R_181 := R_181.right_of_left P_176_left_R_181

end DartLean
