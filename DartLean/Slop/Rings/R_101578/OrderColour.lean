module

public import DartLean.Slop.Rings.R_101578.OrderGlue

@[expose] public section

/-! # Colour embeddings, colour families (C), grid transports (Tr), colour shifts (A) in `𝒞`

* `IsColourEmb G`: `G : X ×ₗ [N] → X` strictly monotone with tame image and open end gaps (a
  "tame colour embedding with open end gaps"); `exists_isColourEmb` (`exists_tameIn` with `K = X`).
* `colourMap G κ = b^G_κ : p ↦ G(p, κ p)`; `colourMap_mem_C`: **every** `b^G_κ` lies in `𝒞`
  (for any `κ`).
* `exists_C_transport` (**(Tr)** in `𝒞`): for colour embeddings `G₁` (`N₁ ≥ 1` colours) and `G`,
  `n ∈ 𝒞` and any `γ : X → ([N₁] → [N])` with every `γ p` strictly increasing, some `w ∈ 𝒞` has
  `w (G₁ (n p, l)) = G (p, γ p l)` for all `p, l`.
* `exists_C_shift` (**(A)** in `𝒞`): for a colour embedding `G` and strictly increasing
  `γ, γ' : [k] → [N]`, some `w ∈ 𝒞` has `w (G (p, γ l)) = G (p, γ' l)`.

All three come from `IsTameSet.image` (the inner maps `p ↦ (p, κ p)`,
`(p, l) ↦ (n p, l)`, `(p, l) ↦ (p, γ p l)` only need `NoLimitAt`) and `exists_C_comp_eq`.
-/

namespace DartLean

namespace R_101578

open Set

instance (N : ℕ) : Countable (X ×ₗ Fin N) := inferInstanceAs (Countable (X × Fin N))

/-- A tame colour embedding with open end gaps `G : X ×ₗ [N] → X`. -/
def IsColourEmb {N : ℕ} (G : X ×ₗ Fin N → X) : Prop := StrictMono G ∧ IsTameSet (range G)

theorem IsColourEmb.injective {N : ℕ} {G : X ×ₗ Fin N → X} (hG : IsColourEmb G) :
    Function.Injective G := hG.1.injective

/-- Colour embeddings exist for every `N ≥ 1` (`exists_tameIn`). -/
theorem exists_isColourEmb {N : ℕ} (hN : 0 < N) : ∃ G : X ×ₗ Fin N → X, IsColourEmb G := by
  have : Nonempty (X ×ₗ Fin N) := ⟨toLex (X.pt 0, ⟨0, hN⟩)⟩
  have : NoMinOrder (X ×ₗ Fin N) :=
    ⟨fun u => let ⟨p, hp⟩ := exists_lt (ofLex u).1;
      ⟨toLex (p, (ofLex u).2), Prod.Lex.toLex_lt_toLex.mpr (Or.inl hp)⟩⟩
  have : NoMaxOrder (X ×ₗ Fin N) :=
    ⟨fun u => let ⟨p, hp⟩ := exists_gt (ofLex u).1;
      ⟨toLex (p, (ofLex u).2), Prod.Lex.toLex_lt_toLex.mpr (Or.inl hp)⟩⟩
  obtain ⟨G, hG, -, htame, hb, ht⟩ := exists_tameIn (X ×ₗ Fin N) IsOpenConvex.univ True True
  exact ⟨G, hG, ⟨htame, hb.mpr trivial, ht.mpr trivial⟩⟩

/-- `b^G_κ : p ↦ G(p, κ p)`. -/
def colourMap {N : ℕ} (G : X ×ₗ Fin N → X) (κ : X → Fin N) : X → X :=
  fun p => G (toLex (p, κ p))

theorem colourMap_apply {N : ℕ} (G : X ×ₗ Fin N → X) (κ : X → Fin N) (p : X) :
    colourMap G κ p = G (toLex (p, κ p)) := rfl

/-- **(C) in `𝒞`** (for any `κ`): every `b^G_κ` lies in `𝒞`. -/
theorem colourMap_mem_C {N : ℕ} {G : X ×ₗ Fin N → X} (hG : IsColourEmb G) (κ : X → Fin N) :
    colourMap G κ ∈ C := by
  let s : X → X ×ₗ Fin N := fun p => toLex (p, κ p)
  have hs : StrictMono s := fun a b h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have hcomp : colourMap G κ = G ∘ s := rfl
  refine ⟨hG.1.comp hs, ?_⟩
  rw [hcomp]
  refine hG.2.range_comp hG.1 ?_
  rintro ⟨p, j⟩ hu
  have hj : κ p ≠ j := fun h => hu ⟨p, by rw [← h]; rfl⟩
  rcases lt_or_gt_of_ne hj with h | h
  · refine Or.inl ⟨s p, mem_range_self p, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩), ?_⟩
    rintro _ ⟨p', rfl⟩ hp'
    rcases Prod.Lex.toLex_lt_toLex.mp hp' with h' | ⟨h', -⟩
    · exact (hs h').le
    · simp only at h'; rw [h']
  · refine Or.inr (Or.inl ⟨s p, mem_range_self p, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩),
      ?_⟩)
    rintro _ ⟨p', rfl⟩ hp'
    rcases Prod.Lex.toLex_lt_toLex.mp hp' with h' | ⟨h', -⟩
    · exact (hs h').le
    · simp only at h'; rw [h']

/-- The inner map `(p, l) ↦ (p, γ p l)` has no gap at a limit cut. -/
theorem noLimit_fibre {a b : ℕ} (ha : 0 < a) (γ : X → Fin a → Fin b) (hγ : ∀ p, StrictMono (γ p)) :
    ∀ u ∉ range (fun v : X ×ₗ Fin a => (toLex ((ofLex v).1, γ (ofLex v).1 (ofLex v).2) :
      X ×ₗ Fin b)), NoLimitAt (range (fun v : X ×ₗ Fin a =>
        (toLex ((ofLex v).1, γ (ofLex v).1 (ofLex v).2) : X ×ₗ Fin b))) u := by
  classical
  set F := fun v : X ×ₗ Fin a => (toLex ((ofLex v).1, γ (ofLex v).1 (ofLex v).2) : X ×ₗ Fin b)
  have hF : ∀ p l, F (toLex (p, l)) = toLex (p, γ p l) := fun _ _ => rfl
  rintro ⟨p, j⟩ hu
  have hne : ∀ l, γ p l ≠ j := fun l h => hu ⟨toLex (p, l), by rw [hF, h]; rfl⟩
  by_cases hex : ∃ l, γ p l < j
  · -- the largest colour below `j`
    let L := (Finset.univ.filter fun l => γ p l < j)
    have hL : L.Nonempty := let ⟨l, hl⟩ := hex; ⟨l, by simp [L, hl]⟩
    set l₀ := L.max' hL
    have hl₀ : γ p l₀ < j := by simpa [L] using L.max'_mem hL
    refine Or.inl ⟨F (toLex (p, l₀)), mem_range_self _, by
      rw [hF]; exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hl₀⟩), ?_⟩
    rintro _ ⟨⟨p', l⟩, rfl⟩ hlt
    change toLex (p', γ p' l) < toLex (p, j) at hlt
    change toLex (p', γ p' l) ≤ toLex (p, γ p l₀)
    rcases Prod.Lex.toLex_lt_toLex.mp hlt with h | ⟨h, h'⟩
    · exact ((Prod.Lex.toLex_lt_toLex (x := (p', γ p' l)) (y := (p, γ p l₀))).mpr (Or.inl h)).le
    · simp only at h h'; subst h
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,
        (hγ p').monotone (L.le_max' l (by simp [L, h']))⟩)
  · push Not at hex
    have hgt : ∀ l, j < γ p l := fun l => lt_of_le_of_ne (hex l) (hne l).symm
    let l₀ : Fin a := ⟨0, ha⟩
    refine Or.inr (Or.inl ⟨F (toLex (p, l₀)), mem_range_self _, by
      rw [hF]; exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hgt l₀⟩), ?_⟩)
    rintro _ ⟨⟨p', l⟩, rfl⟩ hlt
    change toLex (p, j) < toLex (p', γ p' l) at hlt
    change toLex (p, γ p l₀) ≤ toLex (p', γ p' l)
    rcases Prod.Lex.toLex_lt_toLex.mp hlt with h | ⟨h, -⟩
    · exact ((Prod.Lex.toLex_lt_toLex (x := (p, γ p l₀)) (y := (p', γ p' l))).mpr (Or.inl h)).le
    · simp only at h; subst h
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, (hγ p).monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))⟩)

/-- The inner map `(p, l) ↦ (n p, l)` (`n ∈ 𝒞`) has no gap at a limit cut. -/
theorem noLimit_base {a : ℕ} (ha : 0 < a) {n : X → X} (hn : n ∈ C) :
    ∀ u ∉ range (fun v : X ×ₗ Fin a => (toLex (n (ofLex v).1, (ofLex v).2) : X ×ₗ Fin a)),
      NoLimitAt (range (fun v : X ×ₗ Fin a =>
        (toLex (n (ofLex v).1, (ofLex v).2) : X ×ₗ Fin a))) u := by
  set F := fun v : X ×ₗ Fin a => (toLex (n (ofLex v).1, (ofLex v).2) : X ×ₗ Fin a)
  have hF : ∀ p l, F (toLex (p, l)) = toLex (n p, l) := fun _ _ => rfl
  rintro ⟨x, j⟩ hu
  have hx : x ∉ range n := by rintro ⟨p, rfl⟩; exact hu ⟨toLex (p, j), rfl⟩
  have hlt : ∀ p (l : Fin a), (toLex (n p, l) : X ×ₗ Fin a) < toLex (x, j) ↔ n p < x := by
    intro p l
    rw [Prod.Lex.toLex_lt_toLex]
    exact ⟨fun h => h.elim id fun ⟨h, _⟩ => absurd ⟨p, h⟩ hx, Or.inl⟩
  have hgt : ∀ p (l : Fin a), (toLex (x, j) : X ×ₗ Fin a) < toLex (n p, l) ↔ x < n p := by
    intro p l
    rw [Prod.Lex.toLex_lt_toLex]
    exact ⟨fun h => h.elim id fun ⟨h, _⟩ => absurd ⟨p, h.symm⟩ hx, Or.inl⟩
  let top : Fin a := ⟨a - 1, by omega⟩
  let bot : Fin a := ⟨0, ha⟩
  rcases hn.2.noLimit hx with ⟨_, ⟨p, rfl⟩, hpx, hm⟩ | ⟨_, ⟨p, rfl⟩, hpx, hm⟩ | h | h
  · refine Or.inl ⟨F (toLex (p, top)), mem_range_self _, (hlt p top).mpr hpx, ?_⟩
    rintro _ ⟨⟨p', l⟩, rfl⟩ h'
    change toLex (n p', l) < toLex (x, j) at h'
    rw [hlt] at h'
    change toLex (n p', l) ≤ toLex (n p, top)
    rcases lt_or_eq_of_le (hm _ (mem_range_self p') h') with h'' | h''
    · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h'')).le
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨h'', Fin.le_iff_val_le_val.mpr (by
        simp only [top]; omega)⟩)
  · refine Or.inr (Or.inl ⟨F (toLex (p, bot)), mem_range_self _, (hgt p bot).mpr hpx, ?_⟩)
    rintro _ ⟨⟨p', l⟩, rfl⟩ h'
    change toLex (x, j) < toLex (n p', l) at h'
    rw [hgt] at h'
    change toLex (n p, bot) ≤ toLex (n p', l)
    rcases lt_or_eq_of_le (hm _ (mem_range_self p') h') with h'' | h''
    · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h'')).le
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨h'', Fin.le_iff_val_le_val.mpr (Nat.zero_le _)⟩)
  · refine Or.inr (Or.inr (Or.inl ?_))
    rintro _ ⟨⟨p', l⟩, rfl⟩
    exact (hgt p' l).mpr (h _ (mem_range_self p'))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rintro _ ⟨⟨p', l⟩, rfl⟩
    exact (hlt p' l).mpr (h _ (mem_range_self p'))

/-- `(p, l) ↦ G (p, γ p l)` is tame with open end gaps. -/
theorem isTameSet_fibre {a b : ℕ} (ha : 0 < a) {G : X ×ₗ Fin b → X} (hG : IsColourEmb G)
    (γ : X → Fin a → Fin b) (hγ : ∀ p, StrictMono (γ p)) :
    StrictMono (fun v : X ×ₗ Fin a => G (toLex ((ofLex v).1, γ (ofLex v).1 (ofLex v).2))) ∧
      IsTameSet (range fun v : X ×ₗ Fin a => G (toLex ((ofLex v).1, γ (ofLex v).1 (ofLex v).2))) := by
  have hF : StrictMono (fun v : X ×ₗ Fin a =>
      (toLex ((ofLex v).1, γ (ofLex v).1 (ofLex v).2) : X ×ₗ Fin b)) := by
    rintro ⟨p, l⟩ ⟨p', l'⟩ h
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h, h'⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
    · simp only at h h'; subst h
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hγ p h'⟩)
  exact ⟨hG.1.comp hF, hG.2.range_comp hG.1 (noLimit_fibre ha γ hγ)⟩

/-- `(p, l) ↦ G₁ (n p, l)` is tame with open end gaps. -/
theorem isTameSet_base {a : ℕ} (ha : 0 < a) {G : X ×ₗ Fin a → X} (hG : IsColourEmb G)
    {n : X → X} (hn : n ∈ C) :
    StrictMono (fun v : X ×ₗ Fin a => G (toLex (n (ofLex v).1, (ofLex v).2))) ∧
      IsTameSet (range fun v : X ×ₗ Fin a => G (toLex (n (ofLex v).1, (ofLex v).2))) := by
  have hF : StrictMono (fun v : X ×ₗ Fin a => (toLex (n (ofLex v).1, (ofLex v).2) : X ×ₗ Fin a)) := by
    rintro ⟨p, l⟩ ⟨p', l'⟩ h
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h, h'⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hn.1 h))
    · simp only at h h'; subst h
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h'⟩)
  exact ⟨hG.1.comp hF, hG.2.range_comp hG.1 (noLimit_base ha hn)⟩

/-- **(Tr) in `𝒞`**. -/
theorem exists_C_transport {N₁ N : ℕ} (hN₁ : 0 < N₁) {G₁ : X ×ₗ Fin N₁ → X} (hG₁ : IsColourEmb G₁)
    {G : X ×ₗ Fin N → X} (hG : IsColourEmb G) {n : X → X} (hn : n ∈ C)
    (γ : X → Fin N₁ → Fin N) (hγ : ∀ p, StrictMono (γ p)) :
    ∃ w ∈ C, ∀ p l, w (G₁ (toLex (n p, l))) = G (toLex (p, γ p l)) := by
  have : Nonempty (X ×ₗ Fin N₁) := ⟨toLex (X.pt 0, ⟨0, hN₁⟩)⟩
  obtain ⟨h1, h2⟩ := isTameSet_base hN₁ hG₁ hn
  obtain ⟨h3, h4⟩ := isTameSet_fibre hN₁ hG γ hγ
  obtain ⟨w, hw, hwf⟩ := exists_C_comp_eq h1 h2 h3 h4
  exact ⟨w, hw, fun p l => congrFun hwf (toLex (p, l))⟩

/-- **(A) in `𝒞`**. -/
theorem exists_C_shift {k N : ℕ} {G : X ×ₗ Fin N → X} (hG : IsColourEmb G)
    {γ γ' : Fin k → Fin N} (hγ : StrictMono γ) (hγ' : StrictMono γ') :
    ∃ w ∈ C, ∀ p l, w (G (toLex (p, γ l))) = G (toLex (p, γ' l)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨G', hG'⟩ := exists_isColourEmb (N := 1) one_pos
    exact ⟨colourMap G' fun _ => 0, colourMap_mem_C hG' _, fun _ l => l.elim0⟩
  have : Nonempty (X ×ₗ Fin k) := ⟨toLex (X.pt 0, ⟨0, hk⟩)⟩
  obtain ⟨h1, h2⟩ := isTameSet_fibre hk hG (fun _ => γ) fun _ => hγ
  obtain ⟨h3, h4⟩ := isTameSet_fibre hk hG (fun _ => γ') fun _ => hγ'
  obtain ⟨w, hw, hwf⟩ := exists_C_comp_eq h1 h2 h3 h4
  exact ⟨w, hw, fun p l => congrFun hwf (toLex (p, l))⟩

end R_101578

end DartLean
