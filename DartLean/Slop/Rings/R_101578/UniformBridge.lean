module

public import DartLean.Slop.Rings.R_101578.Monoid
public import DartLean.Slop.SkewMonoidField.TheoremU

@[expose] public section

/-! # `M_ord⁺` satisfies the colour-family hypothesis

`ColourFamilies Mord` (`instColourFamilies`): for `m ∈ S₀` and nonempty finite `E ⊆ S₀` take
`E' = E ∪ E·m` (as maps), `N = #E + 1` colours, the colourings `c` of the atoms of `E'`, and
`b_c = b^{G_N}_{c ∘ atom}` (in `S₀` by (C)). Isolation is injectivity of `G_N`. With `T_n` the set
of atoms meeting `n m (X)` and `T'_n` those meeting `n(X)`, `b_c n m` depends only on `c|T_n`
while `c ↦ b_c n₀` is injective on `c|T'_{n₀}`; `T_n ⊊ T'_n` because `m` is not onto and `n` is
injective (the atom of `n y`, `y ∉ m(X)`, is outside `n m (X)`). For `n₀` maximising `#T_n`,
`#{b_c n m} ≤ #E · N^{#T_{n₀}} < N^{#T_{n₀} + 1} ≤ #{b_c n₀}`.
-/

namespace DartLean

namespace R_101578

open Set SkewMonoidField

theorem mem_image_any {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image _ _ inst f s ↔ ∃ a ∈ s, f a = b := @Finset.mem_image _ _ inst _ _ _

namespace Mord

/-- `b^{G_N}_κ` as an element of `M_ord⁺`. -/
noncomputable def colourElt (E : Finset (X → X)) (hE : (E : Set (X → X)) ⊆ S0) {N : ℕ} (hN : 0 < N)
    (c : (E → Bool) → Fin N) : Mord :=
  ⟨colourMap (Gc N) (c ∘ sig E), Or.inr (S0.colourMap_mem E hE hN (atomConst_sig E c))⟩

theorem fn_colourElt (E : Finset (X → X)) (hE : (E : Set (X → X)) ⊆ S0) {N : ℕ} (hN : 0 < N)
    (c : (E → Bool) → Fin N) (x : X) :
    fn (colourElt E hE hN c) x = Gc N (toLex (x, c (sig E x))) := rfl

theorem ext_fn {a b : Mord} (h : ∀ x, fn a x = fn b x) : a = b := Subtype.ext (funext h)

theorem fn_mul_apply (a b : Mord) (x : X) : fn (a * b) x = fn a (fn b x) := rfl

end Mord

open Mord Classical in
/-- The colour families (`ColourFamilies`) for `M_ord⁺`. -/
instance instColourFamilies : ColourFamilies Mord := by
  refine ColourFamilies.of_indexed fun m hm E hE hE1 => ?_
  have hmS : fn m ∈ S0 := mem_S0_of_ne_one hm
  have hES : ∀ n ∈ E, fn n ∈ S0 := fun n hn => mem_S0_of_ne_one (hE1 n hn)
  -- the maps `E' = E ∪ E m`
  let Ef : Finset (X → X) := E.image fn ∪ E.image fun n => fn n ∘ fn m
  have hEf : (Ef : Set (X → X)) ⊆ S0 := by
    intro f hf
    simp only [Ef, Finset.coe_union, Finset.coe_image, mem_union, mem_image,
      Finset.mem_coe] at hf
    rcases hf with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · exact hES n hn
    · exact S0.comp_mem (hES n hn) hmS
  have hmemE : ∀ n ∈ E, fn n ∈ Ef := fun n hn => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)
  have hmemEm : ∀ n ∈ E, fn n ∘ fn m ∈ Ef := fun n hn =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun n => fn n ∘ fn m) hn)
  set N := E.card + 1 with hN
  have hN0 : 0 < N := Nat.succ_pos _
  let b : ((Ef → Bool) → Fin N) → Mord := colourElt Ef hEf hN0
  -- atoms met by `n m (X)` and by `n (X)`
  let T : Mord → Finset (Ef → Bool) := fun n =>
    Finset.univ.filter fun s => ∃ x, sig Ef (fn n (fn m x)) = s
  let T' : Mord → Finset (Ef → Bool) := fun n =>
    Finset.univ.filter fun s => ∃ x, sig Ef (fn n x) = s
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image E (fun n => (T n).card) hE
  refine ⟨(Ef → Bool) → Fin N, inferInstance, b, n₀, hn₀, ?_, ?_⟩
  · -- isolation: injectivity of `G_N`
    intro c c' n _ h
    apply ext_fn
    intro x
    have := congrArg (fun a => fn a x) h
    simp only [fn_mul_apply, b, fn_colourElt] at this
    exact congrArg (fun u => (ofLex u).1) ((Gc_isColourEmb hN0).injective this)
  · -- the count
    set τ := (T n₀).card
    -- extension of a colouring of a set of atoms
    let ext : (S : Finset (Ef → Bool)) → (S → Fin N) → (Ef → Bool) → Fin N :=
      fun S d s => if h : s ∈ S then d ⟨s, h⟩ else 0
    -- upper bound: `b_c n m` only depends on `c|T n`
    have hupper : ∀ n ∈ E, (Finset.univ.image fun c => b c * n * m).card ≤ N ^ τ := by
      intro n hn
      have hsub : (Finset.univ.image fun c => b c * n * m) ⊆
          Finset.univ.image fun d : T n → Fin N => b (ext (T n) d) * n * m := by
        intro a ha
        rw [mem_image_any] at ha ⊢
        obtain ⟨c, -, rfl⟩ := ha
        refine ⟨fun s => c s.val, Finset.mem_univ _, ext_fn fun x => ?_⟩
        simp only [fn_mul_apply, b, fn_colourElt, ext]
        rw [dite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩)]
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      exact Nat.pow_le_pow_right hN0 (hmax n hn)
    have hle : ((Finset.univ ×ˢ E).image fun p : ((Ef → Bool) → Fin N) × Mord =>
        b p.1 * p.2 * m).card ≤ E.card * N ^ τ := by
      have hsub : ((Finset.univ ×ˢ E).image fun p : ((Ef → Bool) → Fin N) × Mord =>
          b p.1 * p.2 * m) ⊆ E.biUnion fun n => Finset.univ.image fun c => b c * n * m := by
        intro a ha
        rw [mem_image_any] at ha
        obtain ⟨⟨c, n⟩, hcn, rfl⟩ := ha
        exact Finset.mem_biUnion.mpr ⟨n, (Finset.mem_product.mp hcn).2,
          Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      exact (Finset.sum_le_sum hupper).trans (by rw [Finset.sum_const, smul_eq_mul])
    -- `T n₀ ⊊ T' n₀`
    have hTT : T n₀ ⊂ T' n₀ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs => ?_, fun he => ?_⟩
      · obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl⟩
      · obtain ⟨y, hy⟩ : ∃ y, y ∉ range (fn m) := by
          by_contra h; push Not at h; exact S0.not_surjective hmS h
        have hs : sig Ef (fn n₀ y) ∈ T' n₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩
        rw [← he] at hs
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hs).2
        have := congrFun hx ⟨fn n₀ ∘ fn m, hmemEm n₀ hn₀⟩
        simp only [sig] at this
        have h2 : fn n₀ y ∈ range (fn n₀ ∘ fn m) :=
          (decide_eq_decide.mp this).mp ⟨x, rfl⟩
        obtain ⟨z, hz⟩ := h2
        exact hy ⟨z, injective n₀ hz⟩
    have hcardT : τ + 1 ≤ (T' n₀).card := Finset.card_lt_card hTT
    -- lower bound: `c ↦ b_c n₀` is injective on `c|T' n₀`
    have hlower : N ^ (T' n₀).card ≤ (Finset.univ.image fun c => b c * n₀).card := by
      have hinj : Function.Injective fun d : T' n₀ → Fin N => b (ext (T' n₀) d) * n₀ := by
        intro d d' h
        funext s
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp s.property).2
        have := congrArg (fun a => fn a x) h
        simp only [fn_mul_apply, b, fn_colourElt, ext] at this
        have h' := congrArg (fun u => (ofLex u).2) ((Gc_isColourEmb hN0).injective this)
        simp only [hx, dite_eq_left s.property] at h'
        exact h'
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (T' n₀ → Fin N)))
        (t := Finset.univ.image fun c => b c * n₀) (fun d => b (ext (T' n₀) d) * n₀)
        (fun d _ => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hinj.injOn
      rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this
    have h1 : E.card * N ^ τ < N ^ (τ + 1) := by
      calc E.card * N ^ τ < N * N ^ τ :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hN0 _)
        _ = N ^ (τ + 1) := by rw [pow_succ, mul_comm]
    have h2 : N ^ (τ + 1) ≤ N ^ (T' n₀).card := Nat.pow_le_pow_right hN0 hcardT
    convert lt_of_le_of_lt hle (lt_of_lt_of_le h1 (h2.trans hlower)) using 3

/-! ### Uniform families (`UniformFamilies`) -/

theorem pow_add_lt_two_mul_pow (k a M : ℕ) (hM : 2 * k * a < M) : (M + a) ^ k < 2 * M ^ k := by
  have key : ∀ k : ℕ, M * (M + a) ^ k ≤ M ^ (k + 1) + k * a * (M + a) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : M ^ (k + 1) ≤ (M + a) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
      calc M * (M + a) ^ (k + 1) = (M + a) * (M * (M + a) ^ k) := by ring
        _ ≤ (M + a) * (M ^ (k + 1) + k * a * (M + a) ^ k) := Nat.mul_le_mul_left _ ih
        _ = M ^ (k + 2) + a * M ^ (k + 1) + k * a * (M + a) ^ (k + 1) := by ring
        _ ≤ M ^ (k + 2) + a * (M + a) ^ (k + 1) + k * a * (M + a) ^ (k + 1) := by
          gcongr
        _ = M ^ (k + 1 + 1) + (k + 1) * a * (M + a) ^ (k + 1) := by ring
  have h := key k
  have hM0 : 0 < M := by omega
  have hpos : 0 < (M + a) ^ k := pow_pos (by omega) _
  have : M * (M + a) ^ k < M * (2 * M ^ k) := by
    have h2 : 2 * (k * a * (M + a) ^ k) < M * (M + a) ^ k := by
      calc 2 * (k * a * (M + a) ^ k) = (2 * k * a) * (M + a) ^ k := by ring
        _ < M * (M + a) ^ k := Nat.mul_lt_mul_of_pos_right hM hpos
    rw [pow_succ] at h
    have : M * (2 * M ^ k) = 2 * (M ^ k * M) := by ring
    rw [this]
    linarith
  exact Nat.lt_of_mul_lt_mul_left this

namespace Mord

variable (E : Finset (X → X)) (hE : (E : Set (X → X)) ⊆ S0)

open Classical in
/-- The atoms met by `n(X)`. -/
noncomputable def Tset (n : Mord) : Finset (E → Bool) :=
  Finset.univ.filter fun s => ∃ x, sig E (fn n x) = s

open Classical in
/-- Extend a colouring of a set of atoms by `0`. -/
noncomputable def extS {β : Type*} {N : ℕ} (hN : 0 < N) (S : Finset β) (d : S → Fin N) :
    β → Fin N := fun s => if h : s ∈ S then d ⟨s, h⟩ else ⟨0, hN⟩

theorem extS_of_mem {β : Type*} {N : ℕ} (hN : 0 < N) {S : Finset β} (d : S → Fin N) {s : β}
    (h : s ∈ S) : extS hN S d s = d ⟨s, h⟩ := by
  classical
  simp only [extS, dite_eq_left h]

theorem sig_mem_Tset (n : Mord) (x : X) : sig E (fn n x) ∈ Tset E n := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩

/-- **(T) on atoms**: elements of `E` meeting the same atoms are equal. -/
theorem eq_of_Tset_eq {n n' : Mord} (hn : fn n ∈ E) (hn' : fn n' ∈ E) (hn1 : n ≠ 1)
    (hn'1 : n' ≠ 1) (h : Tset E n = Tset E n') : n = n' := by
  classical
  have hrange : ∀ {a b : Mord}, fn b ∈ E → Tset E a ⊆ Tset E b → range (fn a) ⊆ range (fn b) := by
    intro a b hb hab y ⟨x, hx⟩
    obtain ⟨x', hx'⟩ := (Finset.mem_filter.mp (hab (sig_mem_Tset E a x))).2
    have := congrFun hx' ⟨fn b, hb⟩
    simp only [sig] at this
    rw [← hx]
    exact (decide_eq_decide.mp this).mp ⟨x', rfl⟩
  apply Subtype.ext
  exact S0.eq_of_range_eq (mem_S0_of_ne_one hn1) (mem_S0_of_ne_one hn'1)
    ((hrange hn' h.le).antisymm (hrange hn h.ge))

/-- The isolating family of `Ea`. -/
theorem exists_isolating [DecidableEq Mord] (Ea : Finset Mord) (hEa : Ea.Nonempty) (hEa1 : ∀ n ∈ Ea, n ≠ 1)
    (hsub : ∀ n ∈ Ea, fn n ∈ E) {N₁ : ℕ} (hN₁ : Ea.card ≤ N₁) (hpos : 0 < N₁) :
    ∃ na ∈ Ea, IsIsolating Ea (Finset.univ.image fun d : Tset E na → Fin N₁ =>
      colourElt E hE hpos (extS hpos (Tset E na) d)) na := by
  classical
  obtain ⟨na, hna, hmax⟩ := Finset.exists_max_image Ea (fun n => (Tset E n).card) hEa
  refine ⟨na, hna, ?_, ?_⟩
  · intro b hb b' hb' n _ h
    rw [mem_image_any] at hb
    obtain ⟨c, -, rfl⟩ := hb
    rw [mem_image_any] at hb'
    obtain ⟨c', -, rfl⟩ := hb'
    apply ext_fn
    intro x
    have := congrArg (fun a => fn a x) h
    simp only [fn_mul_apply, fn_colourElt] at this
    exact congrArg (fun u => (ofLex u).1) ((Gc_isColourEmb hpos).injective this)
  · set t := (Tset E na).card
    have ht : 0 < t := Finset.card_pos.mpr ⟨_, sig_mem_Tset E na (X.pt 0)⟩
    -- the monomials `b n`, `n ≠ na`
    have hupper : ∀ n ∈ Ea.erase na, ((Finset.univ.image fun d : Tset E na → Fin N₁ =>
        colourElt E hE hpos (extS hpos (Tset E na) d)).image (· * n)).card ≤ N₁ ^ (t - 1) := by
      intro n hn
      obtain ⟨hne, hnEa⟩ := Finset.mem_erase.mp hn
      let I := Tset E n ∩ Tset E na
      have hI : I.card ≤ t - 1 := by
        have hss : I ⊂ Tset E na := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun he => hne ?_⟩
          have hsub' : Tset E na ⊆ Tset E n := by
            intro s hs; rw [← he] at hs; exact (Finset.mem_inter.mp hs).1
          have heq : Tset E n = Tset E na :=
            (Finset.eq_of_subset_of_card_le hsub' (hmax n hnEa)).symm
          exact eq_of_Tset_eq E (hsub n hnEa) (hsub na hna) (hEa1 n hnEa) (hEa1 na hna) heq
        have := Finset.card_lt_card hss; omega
      have hs : ((Finset.univ.image fun d : Tset E na → Fin N₁ =>
          colourElt E hE hpos (extS hpos (Tset E na) d)).image (· * n)) ⊆
          Finset.univ.image fun d' : I → Fin N₁ =>
            colourElt E hE hpos (extS hpos (Tset E na)
              (fun s => if h : s.val ∈ I then d' ⟨s.val, h⟩ else ⟨0, hpos⟩)) * n := by
        intro a ha
        rw [mem_image_any] at ha
        obtain ⟨_, hb, rfl⟩ := ha
        rw [mem_image_any] at hb
        obtain ⟨d, -, rfl⟩ := hb
        rw [mem_image_any]
        refine ⟨fun s => d ⟨s.val, (Finset.mem_inter.mp s.property).2⟩,
          Finset.mem_univ _, ext_fn fun x => ?_⟩
        simp only [fn_mul_apply, fn_colourElt]
        congr 3
        by_cases h : sig E (fn n x) ∈ Tset E na
        · have hI' : sig E (fn n x) ∈ I := Finset.mem_inter.mpr ⟨sig_mem_Tset E n x, h⟩
          rw [extS_of_mem _ _ h, extS_of_mem _ _ h, dite_eq_left hI']
        · simp only [extS, dite_eq_right h]
      refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      exact Nat.pow_le_pow_right hpos hI
    have hle : (((Finset.univ.image fun d : Tset E na → Fin N₁ =>
        colourElt E hE hpos (extS hpos (Tset E na) d)) ×ˢ Ea.erase na).image
          (fun p => p.1 * p.2)).card ≤ (Ea.card - 1) * N₁ ^ (t - 1) := by
      have hsub' : (((Finset.univ.image fun d : Tset E na → Fin N₁ =>
          colourElt E hE hpos (extS hpos (Tset E na) d)) ×ˢ Ea.erase na).image
            fun p => p.1 * p.2) ⊆ (Ea.erase na).biUnion fun n =>
              (Finset.univ.image fun d : Tset E na → Fin N₁ =>
                colourElt E hE hpos (extS hpos (Tset E na) d)).image (· * n) := by
        intro a ha
        rw [mem_image_any] at ha
        obtain ⟨⟨b, n⟩, hbn, rfl⟩ := ha
        obtain ⟨hb, hn⟩ := Finset.mem_product.mp hbn
        exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
      refine (Finset.card_le_card hsub').trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_sum hupper).trans ?_
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hna]
    have hlower : N₁ ^ t ≤ ((Finset.univ.image fun d : Tset E na → Fin N₁ =>
        colourElt E hE hpos (extS hpos (Tset E na) d)).image (· * na)).card := by
      rw [Finset.image_image]
      have hinj : Function.Injective ((· * na) ∘ fun d : Tset E na → Fin N₁ =>
          colourElt E hE hpos (extS hpos (Tset E na) d)) := by
        intro d d' h
        simp only [Function.comp_apply] at h
        funext s
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp s.property).2
        have := congrArg (fun a => fn a x) h
        simp only [fn_mul_apply, fn_colourElt] at this
        have h' := congrArg (fun u => (ofLex u).2) ((Gc_isColourEmb hpos).injective this)
        simp only [hx, extS_of_mem _ _ s.property] at h'
        exact h'
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe]
    have hlt : (Ea.card - 1) * N₁ ^ (t - 1) < N₁ ^ t := by
      have : N₁ ^ t = N₁ * N₁ ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hpos _)
    convert lt_of_le_of_lt hle (lt_of_lt_of_le hlt hlower) using 3
    ext x; simp

/-! #### Grid transports -/

/-- The colour ladder `γ^ν`: identity below `cs`, `N₁ + v` at `cs`, and
`N₁ + N' + l` above. -/
def ladder {N₁ N' : ℕ} (cs : Fin N₁) (v : Fin N') (l : Fin N₁) : Fin (N' + 2 * N₁) :=
  if l < cs then ⟨l, by omega⟩ else if l = cs then ⟨N₁ + v, by omega⟩ else ⟨N₁ + N' + l, by omega⟩

theorem ladder_strictMono {N₁ N' : ℕ} (cs : Fin N₁) (v : Fin N') : StrictMono (ladder cs v) := by
  intro l l' h
  have h' : l.val < l'.val := h
  simp only [ladder]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem ladder_middle {N₁ N' : ℕ} {cs : Fin N₁} {v : Fin N'} {l : Fin N₁}
    (h : N₁ ≤ (ladder cs v l).val ∧ (ladder cs v l).val < N₁ + N') : l = cs := by
  simp only [ladder] at h
  split_ifs at h with h1 h2
  · simp only [Fin.lt_def] at h1; simp only at h; omega
  · exact h2
  · simp only at h; omega

theorem ladder_self {N₁ N' : ℕ} (cs : Fin N₁) (v : Fin N') : (ladder cs v cs).val = N₁ + v := by
  simp [ladder]


section Transport

variable (na nb : Mord)

/-- The block of `p`: the atoms of `na p` and `nb p`. -/
noncomputable def jmap (p : X) : (E → Bool) × (E → Bool) := (sig E (fn na p), sig E (fn nb p))

open Classical in
/-- The nonempty blocks. -/
noncomputable def Bset : Finset ((E → Bool) × (E → Bool)) :=
  Finset.univ.filter fun β => ∃ p, jmap E na nb p = β

theorem jmap_mem (p : X) : jmap E na nb p ∈ Bset E na nb := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, rfl⟩

variable {E} in
theorem blockConst_jmap {β : Type*} (hna : fn na ∈ E) (hnb : fn nb ∈ E)
    (f : (E → Bool) × (E → Bool) → β) : BlockConst E fun p => f (jmap E na nb p) := by
  intro p q h
  simp only
  congr 1
  simp only [jmap, Prod.mk.injEq]
  constructor
  · funext m; exact decide_eq_decide.mpr (h _ hna m.val m.property)
  · funext m; exact decide_eq_decide.mpr (h _ hnb m.val m.property)

/-- The grid element `σ_μ`. -/
noncomputable def sigma (hna : fn na ∈ E) (hnb : fn nb ∈ E) {N : ℕ} (hN : 0 < N)
    (μ : Bset E na nb → Fin N) : Mord :=
  ⟨colourMap (Gc N) fun p => extS hN (Bset E na nb) μ (jmap E na nb p),
    Or.inr (S0.blockMap_mem E hE hN (blockConst_jmap na nb hna hnb _))⟩

theorem fn_sigma (hna : fn na ∈ E) (hnb : fn nb ∈ E) {N : ℕ} (hN : 0 < N)
    (μ : Bset E na nb → Fin N) (p : X) :
    fn (sigma E hE na nb hna hnb hN μ) p =
      Gc N (toLex (p, μ ⟨jmap E na nb p, jmap_mem E na nb p⟩)) := by
  simp only [sigma, fn, colourMap, extS_of_mem _ _ (jmap_mem E na nb p)]

open Classical in
/-- One side of the transport. -/
theorem side_transport [DecidableEq Mord] (hna : fn na ∈ E) (hnb : fn nb ∈ E) {n : Mord} (hn : fn n ∈ E)
    (π : (E → Bool) × (E → Bool) → (E → Bool)) (hπ : ∀ p, π (jmap E na nb p) = sig E (fn n p))
    {N₁ N' : ℕ} (hN₁ : 0 < N₁) (hN' : 0 < N') (cs : (E → Bool) → Fin N₁) :
    ∃ W : Finset Mord,
      IsTransport (Finset.univ.image fun c => colourElt E hE hN₁ c * n)
        (colourElt E hE hN₁ cs * n) W
        (Finset.univ.image (sigma E hE na nb hna hnb (N := N' + 2 * N₁) (by omega))) ∧
      N' ^ (Bset E na nb).card ≤ (W.image (· * (colourElt E hE hN₁ cs * n))).card := by
  have hN : 0 < N' + 2 * N₁ := by omega
  let B := Bset E na nb
  let γ : (B → Fin N') → X → Fin N₁ → Fin (N' + 2 * N₁) := fun ν p =>
    ladder (cs (π (jmap E na nb p))) (ν ⟨jmap E na nb p, jmap_mem E na nb p⟩)
  have hγ : ∀ ν p, StrictMono (γ ν p) := fun ν p => ladder_strictMono _ _
  have hγE : ∀ ν, BlockConst E (γ ν) := fun ν => by
    have : γ ν = fun p => (fun β => ladder (cs (π β)) (extS hN' B ν β)) (jmap E na nb p) := by
      funext p
      simp only [γ]
      rw [extS_of_mem _ _ (jmap_mem E na nb p)]
    rw [this]
    exact blockConst_jmap na nb hna hnb (fun β => ladder (cs (π β)) (extS hN' B ν β))
  have hex := fun ν => S0.exists_transport E hE hn hN₁ hN (hγ ν) (hγE ν)
  choose w hwS hw using hex
  let wM : (B → Fin N') → Mord := fun ν => ⟨w ν, Or.inr (hwS ν)⟩
  -- the transported monomials
  have key : ∀ ν c p, fn (wM ν * (colourElt E hE hN₁ c * n)) p =
      Gc (N' + 2 * N₁) (toLex (p, ladder (cs (π (jmap E na nb p)))
        (ν ⟨jmap E na nb p, jmap_mem E na nb p⟩) (c (sig E (fn n p))))) := by
    intro ν c p
    simp only [fn_mul_apply, fn_colourElt]
    exact hw ν p _
  refine ⟨Finset.univ.image wM, ⟨?_, ?_⟩, ?_⟩
  · intro a ha d hd
    rw [mem_image_any] at ha
    obtain ⟨ν, -, rfl⟩ := ha
    rw [mem_image_any] at hd
    obtain ⟨c, -, rfl⟩ := hd
    rw [mem_image_any]
    refine ⟨fun β => ladder (cs (π β.val)) (ν β) (c (π β.val)),
      Finset.mem_univ _, ext_fn fun p => ?_⟩
    rw [fn_sigma, key, hπ]
  · intro a ha a' ha' d hd h
    rw [mem_image_any] at ha
    obtain ⟨ν, -, rfl⟩ := ha
    rw [mem_image_any] at ha'
    obtain ⟨ν', -, rfl⟩ := ha'
    rw [mem_image_any] at hd
    obtain ⟨c, -, rfl⟩ := hd
    apply ext_fn
    intro p
    have h1 : fn (wM ν * (colourElt E hE hN₁ c * n)) p = fn (wM ν' * (colourElt E hE hN₁ cs * n)) p :=
      congrArg (fun a => fn a p) h
    rw [key, key] at h1
    have h2 := congrArg (fun u => ((ofLex u).2 : ℕ))
      ((Gc_isColourEmb hN).injective h1)
    simp only [ofLex_toLex] at h2
    have hmid := ladder_self (cs (π (jmap E na nb p))) (ν' ⟨jmap E na nb p, jmap_mem E na nb p⟩)
    rw [hπ] at hmid h2
    have hc : c (sig E (fn n p)) = cs (sig E (fn n p)) := by
      refine ladder_middle (v := ν ⟨jmap E na nb p, jmap_mem E na nb p⟩) ?_
      rw [h2, hmid]; omega
    simp only [fn_mul_apply, fn_colourElt, hc]
  · rw [Finset.image_image]
    have hinj : Function.Injective ((· * (colourElt E hE hN₁ cs * n)) ∘ wM) := by
      intro ν ν' h
      simp only [Function.comp_apply] at h
      funext β
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp β.property).2
      have h1 : fn (wM ν * (colourElt E hE hN₁ cs * n)) p =
          fn (wM ν' * (colourElt E hE hN₁ cs * n)) p := congrArg (fun a => fn a p) h
      rw [key, key] at h1
      have h2 := congrArg (fun u => ((ofLex u).2 : ℕ)) ((Gc_isColourEmb hN).injective h1)
      simp only [ofLex_toLex] at h2
      rw [hπ, ladder_self, ladder_self] at h2
      have : (⟨jmap E na nb p, jmap_mem E na nb p⟩ : B) = β := Subtype.ext hp
      rw [this] at h2
      exact Fin.ext (by omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]

end Transport

end Mord

attribute [local irreducible] Mord.Tset in
open Classical in
/-- The transport step of `UniformFamilies` for `M_ord⁺`. -/
theorem Mord.transport_step [DecidableEq Mord] (E : Finset (X → X))
    (hE : (E : Set (X → X)) ⊆ S0) (na nb : Mord) (hna : fn na ∈ E) (hnb : fn nb ∈ E) {N₁ : ℕ}
    (hpos : 0 < N₁) (da : Mord.Tset E na → Fin N₁) (db : Mord.Tset E nb → Fin N₁) :
    ∃ V Wa Wb : Finset Mord,
      IsTransport ((Finset.univ.image fun d : Mord.Tset E na → Fin N₁ =>
          Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E na) d)).image (· * na))
        (Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E na) da) * na) Wa V ∧
      IsTransport ((Finset.univ.image fun d : Mord.Tset E nb → Fin N₁ =>
          Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E nb) d)).image (· * nb))
        (Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E nb) db) * nb) Wb V ∧
      V.card < (Wa.image (· * (Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E na) da) * na))).card +
        (Wb.image (· * (Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E nb) db) * nb))).card := by
  open Mord in
  set k := (Bset E na nb).card
  set N' := 2 * k * (2 * N₁) + 1
  have hN' : 0 < N' := by omega
  obtain ⟨Wa, ⟨hWa1, hWa2⟩, hcard_a⟩ := side_transport E hE na nb hna hnb
    hna Prod.fst (fun _ => rfl) hpos hN' (extS hpos (Tset E na) da)
  obtain ⟨Wb, ⟨hWb1, hWb2⟩, hcard_b⟩ := side_transport E hE na nb hna hnb
    hnb Prod.snd (fun _ => rfl) hpos hN' (extS hpos (Tset E nb) db)
  have hsubD : ∀ {i1 i2 : DecidableEq Mord} (n : Mord) (S : Finset (E → Bool)) {x : Mord},
      x ∈ @Finset.image _ _ i1 (· * n) (@Finset.image _ _ i2
        (fun d : S → Fin N₁ => Mord.colourElt E hE hpos (Mord.extS hpos S d)) Finset.univ) →
      x ∈ Finset.univ.image fun c => Mord.colourElt E hE hpos c * n := by
    intro i1 i2 n S x hx
    rw [mem_image_any] at hx
    obtain ⟨_, hb, rfl⟩ := hx
    rw [mem_image_any] at hb
    obtain ⟨d, -, rfl⟩ := hb
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hN : 0 < N' + 2 * N₁ := by omega
  refine ⟨Finset.univ.image (Mord.sigma E hE na nb hna hnb hN), Wa, Wb, ?_, ?_, ?_⟩
  · exact ⟨fun w hw d hd => hWa1 w hw d (hsubD na (Mord.Tset E na) hd),
      fun w hw w' hw' d hd => hWa2 w hw w' hw' d (hsubD na (Mord.Tset E na) hd)⟩
  · exact ⟨fun w hw d hd => hWb1 w hw d (hsubD nb (Mord.Tset E nb) hd),
      fun w hw w' hw' d hd => hWb2 w hw w' hw' d (hsubD nb (Mord.Tset E nb) hd)⟩
  · have hV : (Finset.univ.image (Mord.sigma E hE na nb hna hnb hN)).card ≤
        (N' + 2 * N₁) ^ k := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hpow := pow_add_lt_two_mul_pow k (2 * N₁) N' (by omega)
    have h3 : 2 * N' ^ k ≤ (Wa.image (· * (Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E na) da) * na))).card +
        (Wb.image (· * (Mord.colourElt E hE hpos (Mord.extS hpos (Mord.Tset E nb) db) * nb))).card := by
      have hk : (Bset E na nb).card = k := rfl
      rw [hk] at hcard_a hcard_b; omega
    exact lt_of_le_of_lt hV (lt_of_lt_of_le hpow h3)

attribute [local irreducible] Mord.Tset in
open Mord in
/-- The uniform families (`UniformFamilies`) for `M_ord⁺`: isolation by an
inclusion-maximal atom set (uses (T)), transport into one grid of blocks (uses (C), (Tr)), and
`(N' + 2N₁)^d < 2 N'^d`. -/
instance instUniformFamilies : UniformFamilies Mord := by
  refine ⟨fun Ea Eb hEa hEb hEa1 hEb1 => ?_⟩
  classical
  let E : Finset (X → X) := (Ea ∪ Eb).image fn
  have hE : (E : Set (X → X)) ⊆ S0 := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_union.mp hn with hn | hn
    · exact mem_S0_of_ne_one (hEa1 n hn)
    · exact mem_S0_of_ne_one (hEb1 n hn)
  have hsa : ∀ n ∈ Ea, fn n ∈ E := fun n hn =>
    Finset.mem_image_of_mem _ (Finset.mem_union_left _ hn)
  have hsb : ∀ n ∈ Eb, fn n ∈ E := fun n hn =>
    Finset.mem_image_of_mem _ (Finset.mem_union_right _ hn)
  set N₁ := Ea.card + Eb.card
  have hpos : 0 < N₁ := by have := hEa.card_pos; omega
  obtain ⟨na, hna, hisoa⟩ := exists_isolating E hE Ea hEa hEa1 hsa (N₁ := N₁) (by omega) hpos
  obtain ⟨nb, hnb, hisob⟩ := exists_isolating E hE Eb hEb hEb1 hsb (N₁ := N₁) (by omega) hpos
  refine ⟨_, _, na, nb, hna, hnb, hisoa, hisob, ?_⟩
  intro δa hδa δb hδb
  rw [mem_image_any] at hδa
  obtain ⟨_, hba, rfl⟩ := hδa
  rw [mem_image_any] at hba
  obtain ⟨da, -, rfl⟩ := hba
  rw [mem_image_any] at hδb
  obtain ⟨_, hbb, rfl⟩ := hδb
  rw [mem_image_any] at hbb
  obtain ⟨db, -, rfl⟩ := hbb
  obtain ⟨V, Wa, Wb, h1, h2, h3⟩ :=
    Mord.transport_step E hE na nb (hsa na hna) (hsb nb hnb) hpos da db
  refine ⟨V, Wa, Wb, ?_, ?_, ?_⟩
  · convert h1 using 2
  · convert h2 using 2
  · convert h3 using 3 <;> (ext; simp)

end R_101578

end DartLean
