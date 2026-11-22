module

public import DartLean.Slop.Rings.R_101578.Order
public import DartLean.Slop.Rings.R_101578.OrderCantor
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Tame embeddings into open convex subsets of `X`

`exists_tameIn`: let `α` be a countable nonempty linear order without endpoints and
`K ⊆ X` an open convex set (`IsOpenConvex`: order-connected, nonempty, no min, no max). For any
prescriptions `bO, tO : Prop` there is a strictly monotone `h : α → K` whose image is tame in `K`
with bottom end gap open iff `bO` and top end gap open iff `tO`.

Proof: `Ŷ = Z ×ₗ ℚ` with `Z = α` plus a bottom point iff `bO` and a top point iff
`tO`; the points `(a, 0)` (`a ∈ α`) are marked. `Ŷ` and `J = {q : pt q ∈ K}` are countable and
colour-dense for the colouring by `qOdd`, so the coloured Cantor theorem gives `ι : Ŷ ≃o J`
preserving colours; `h a` is the (unique) point of the singleton block `B_{ι(a, 0)}`. Tameness is
proved in `Ŷ` and transported to `K` (`TameIn.transfer`).
-/

namespace DartLean

namespace R_101578

open Set

/-! ### Colour density from interval conditions -/

theorem colourDense_of {α K : Type*} [LinearOrder α] {c : α → K}
    (hbtw : ∀ k x y, x < y → ∃ z, x < z ∧ z < y ∧ c z = k)
    (habove : ∀ k x, ∃ z, x < z ∧ c z = k) (hbelow : ∀ k x, ∃ z, z < x ∧ c z = k)
    (hne : ∀ k, ∃ z, c z = k) : ColourDense c := by
  intro k lo hi hsep
  rcases lo.eq_empty_or_nonempty with rfl | hlo <;>
    rcases hi.eq_empty_or_nonempty with rfl | hhi
  · obtain ⟨z, hz⟩ := hne k; exact ⟨z, hz, by simp, by simp⟩
  · obtain ⟨z, hz, hzk⟩ := hbelow k (hi.min' hhi)
    exact ⟨z, hzk, by simp, fun y hy => lt_of_lt_of_le hz (hi.min'_le y hy)⟩
  · obtain ⟨z, hz, hzk⟩ := habove k (lo.max' hlo)
    exact ⟨z, hzk, fun x hx => lt_of_le_of_lt (lo.le_max' x hx) hz, by simp⟩
  · obtain ⟨z, h1, h2, hzk⟩ := hbtw k (lo.max' hlo) (hi.min' hhi)
      (hsep _ (lo.max'_mem hlo) _ (hi.min'_mem hhi))
    exact ⟨z, hzk, fun x hx => lt_of_le_of_lt (lo.le_max' x hx) h1,
      fun y hy => lt_of_lt_of_le h2 (hi.min'_le y hy)⟩

/-! ### Transport of tameness along a Galois-type embedding -/

/-- Tameness of `Mh ⊆ γ` transfers to `φ '' Mh ⊆ K` along a strictly monotone `φ : γ → K` with a
right adjoint `ψ` on `K` (`φ u ≤ x ↔ u ≤ ψ x`) such that points of `K` over `Mh` are hit. -/
theorem TameIn.transfer {γ β : Type*} [LinearOrder γ] [LinearOrder β] {Mh : Set γ} {K : Set β}
    {φ : γ → β} {ψ : β → γ} (hφ : StrictMono φ) (hφK : ∀ u, φ u ∈ K)
    (hgal : ∀ x ∈ K, ∀ u, φ u ≤ x ↔ u ≤ ψ x) (hhit : ∀ x ∈ K, ψ x ∈ Mh → φ (ψ x) = x)
    (hM : TameIn univ Mh) :
    TameIn K (φ '' Mh) ∧ (BotOpen K (φ '' Mh) ↔ BotOpen univ Mh) ∧
      (TopOpen K (φ '' Mh) ↔ TopOpen univ Mh) := by
  have hlt : ∀ x ∈ K, ∀ u, x < φ u ↔ ψ x < u := fun x hx u => by
    rw [← not_le, hgal x hx, not_le]
  have hnot : ∀ x ∈ K, x ∉ φ '' Mh → ψ x ∉ Mh := fun x hx hxT h =>
    hxT ⟨ψ x, h, hhit x hx h⟩
  -- below a non-image point: `φ s < x ↔ s < ψ x`
  have hlt' : ∀ x ∈ K, x ∉ φ '' Mh → ∀ s ∈ Mh, φ s < x ↔ s < ψ x := by
    intro x hx hxT s hs
    constructor
    · intro h
      exact lt_of_le_of_ne ((hgal x hx s).mp h.le) fun he => hnot x hx hxT (he ▸ hs)
    · intro h
      exact lt_of_le_of_ne ((hgal x hx s).mpr h.le) fun he => hxT ⟨s, hs, he⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩; exact hφK u
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨z, -, hz, h⟩ := hM.above m hm
    refine ⟨φ z, hφK z, hφ hz, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).imp (fun h => hφ.monotone h) (fun h => hφ h)
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨z, -, hz, h⟩ := hM.below m hm
    refine ⟨φ z, hφK z, hφ hz, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).imp (fun h => hφ.monotone h) (fun h => hφ h)
  · intro x hx hxT
    obtain ⟨z, -, hz, h⟩ := hM.gapAbove (ψ x) trivial (hnot x hx hxT)
    refine ⟨φ z, hφK z, (hlt x hx z).mpr hz, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).imp (fun h => (hlt' x hx hxT s hs).mpr h) (fun h => hφ h)
  · intro x hx hxT
    obtain ⟨z, -, hz, h⟩ := hM.gapBelow (ψ x) trivial (hnot x hx hxT)
    have hzx : φ z < x := by
      refine lt_of_le_of_ne ((hgal x hx z).mpr hz.le) fun he => ?_
      have h3 := (hgal x hx (ψ x)).mpr le_rfl
      have h4 : φ (ψ x) ≤ φ z := h3.trans he.ge
      exact absurd (hφ.le_iff_le.mp h4) (not_le.mpr hz)
    refine ⟨φ z, hφK z, hzx, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).imp (fun h => (hlt x hx s).mpr h) (fun h => hφ h)
  · intro x hx hxT
    rcases hM.noLimit (ψ x) trivial (hnot x hx hxT) with
      ⟨t, ht, htx, hm⟩ | ⟨t, ht, htx, hm⟩ | h | h
    · refine Or.inl ⟨φ t, ⟨t, ht, rfl⟩, (hlt' x hx hxT t ht).mpr htx, ?_⟩
      rintro _ ⟨s, hs, rfl⟩ hsx
      exact hφ.monotone (hm s hs ((hlt' x hx hxT s hs).mp hsx))
    · refine Or.inr (Or.inl ⟨φ t, ⟨t, ht, rfl⟩, (hlt x hx t).mpr htx, ?_⟩)
      rintro _ ⟨s, hs, rfl⟩ hsx
      exact hφ.monotone (hm s hs ((hlt x hx s).mp hsx))
    · refine Or.inr (Or.inr (Or.inl ?_))
      rintro _ ⟨s, hs, rfl⟩
      exact (hlt x hx s).mpr (h s hs)
    · refine Or.inr (Or.inr (Or.inr ?_))
      rintro _ ⟨s, hs, rfl⟩
      exact (hlt' x hx hxT s hs).mpr (h s hs)
  · constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨ψ x, trivial, fun s hs => (hlt x hx s).mp (h _ ⟨s, hs, rfl⟩)⟩
    · rintro ⟨z, -, h⟩
      exact ⟨φ z, hφK z, by rintro _ ⟨s, hs, rfl⟩; exact hφ (h s hs)⟩
  · constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨ψ x, trivial, fun s hs => ?_⟩
      have h1 := h _ ⟨s, hs, rfl⟩
      refine lt_of_le_of_ne ((hgal x hx s).mp h1.le) fun he => ?_
      have := hhit x hx (he ▸ hs)
      rw [← he] at this
      exact absurd this h1.ne
    · rintro ⟨z, -, h⟩
      exact ⟨φ z, hφK z, by rintro _ ⟨s, hs, rfl⟩; exact hφ (h s hs)⟩

/-! ### The marked order `Ŷ = Z ×ₗ ℚ` -/

section Yhat

variable (α : Type*) [LinearOrder α] (bO tO : Prop)

/-- `α` with a bottom point iff `bO` and a top point iff `tO`. -/
def Zext : Type _ := {z : WithBot (WithTop α) // (z = ⊥ → bO) ∧ (z = ⊤ → tO)}

instance : LinearOrder (Zext α bO tO) :=
  inferInstanceAs (LinearOrder {z : WithBot (WithTop α) // (z = ⊥ → bO) ∧ (z = ⊤ → tO)})

instance [Countable α] : Countable (Zext α bO tO) :=
  inferInstanceAs (Countable {_z : Option (Option α) // _})

variable {α bO tO}

/-- The marked copy of `a ∈ α` in `Z`. -/
def Zext.mark (a : α) : Zext α bO tO :=
  ⟨((a : WithTop α) : WithBot (WithTop α)), fun h => absurd h (WithBot.coe_ne_bot),
    fun h => absurd h (by simp)⟩

theorem Zext.mark_strictMono : StrictMono (Zext.mark : α → Zext α bO tO) := fun a b h => by
  change ((a : WithTop α) : WithBot (WithTop α)) < ((b : WithTop α) : WithBot (WithTop α))
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)

theorem Zext.cases (z : Zext α bO tO) :
    (∃ a, z = Zext.mark a) ∨ (z.val = ⊥ ∧ bO ∧ ∀ a, z < Zext.mark a) ∨
      (z.val = ⊤ ∧ tO ∧ ∀ a, Zext.mark a < z) := by
  obtain ⟨z, h1, h2⟩ := z
  induction z using WithBot.recBotCoe with
  | bot => exact Or.inr (Or.inl ⟨rfl, h1 rfl, fun a => WithBot.bot_lt_coe _⟩)
  | coe w =>
    induction w using WithTop.recTopCoe with
    | top => exact Or.inr (Or.inr ⟨rfl, h2 rfl, fun a =>
        WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top a)⟩)
    | coe a => exact Or.inl ⟨a, rfl⟩

theorem Zext.bot_mem (h : bO) : ∃ z : Zext α bO tO, ∀ a, z < Zext.mark a :=
  ⟨⟨⊥, fun _ => h, fun h' => absurd h' (by simp)⟩, fun a => WithBot.bot_lt_coe _⟩

theorem Zext.top_mem (h : tO) : ∃ z : Zext α bO tO, ∀ a, Zext.mark a < z :=
  ⟨⟨⊤, fun h' => absurd h' (by simp), fun _ => h⟩, fun a =>
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top a)⟩

variable (α bO tO) in
/-- `Ŷ = Z ×ₗ ℚ`. -/
abbrev Yhat : Type _ := Zext α bO tO ×ₗ ℚ

/-- The marked points `(a, 0)` of `Ŷ`. -/
def markHat (a : α) : Yhat α bO tO := toLex (Zext.mark a, 0)

theorem markHat_strictMono : StrictMono (markHat : α → Yhat α bO tO) := fun _ _ h =>
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Zext.mark_strictMono h))

/-- Two points of one fibre bracket only points of that fibre. -/
theorem fibre_of_between {z w : Zext α bO tO} {r r' t : ℚ}
    (h1 : (toLex (z, r) : Yhat α bO tO) ≤ toLex (w, t))
    (h2 : (toLex (w, t) : Yhat α bO tO) ≤ toLex (z, r')) : w = z ∧ r ≤ t ∧ t ≤ r' := by
  rw [Prod.Lex.toLex_le_toLex] at h1 h2
  rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨h2', h2⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd h1 (h2' ▸ lt_irrefl _)
  · exact absurd h2 (lt_irrefl _)
  · exact ⟨rfl, h1, h2⟩

theorem markHat_le_iff {a : α} {z : Zext α bO tO} {r : ℚ} :
    markHat a ≤ (toLex (z, r) : Yhat α bO tO) ↔ Zext.mark a < z ∨ (Zext.mark a = z ∧ 0 ≤ r) :=
  Prod.Lex.toLex_le_toLex

variable [Nonempty α] [NoMinOrder α] [NoMaxOrder α]

omit [Nonempty α] [NoMinOrder α] [NoMaxOrder α] in
/-- The marked points form a tame set of `Ŷ`. -/
theorem tameIn_markHat : TameIn univ (range (markHat : α → Yhat α bO tO)) := by
  -- a point strictly inside a fibre interval with no marked point in it
  have free : ∀ (z : Zext α bO tO) (r r' : ℚ), (∀ a, Zext.mark a = z → ¬(r ≤ 0 ∧ 0 ≤ r')) →
      ∀ s ∈ range (markHat : α → Yhat α bO tO),
        s < toLex (z, r) ∨ (toLex (z, r') : Yhat α bO tO) < s := by
    rintro z r r' hz _ ⟨a, rfl⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hw, h1, h2⟩ := fibre_of_between hcon.1 hcon.2
    exact hz a hw ⟨h1, h2⟩
  refine ⟨subset_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨toLex (Zext.mark a, 1), trivial, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, one_pos⟩),
      ?_⟩
    rintro _ ⟨b, rfl⟩
    rcases le_or_gt b a with h | h
    · exact Or.inl (markHat_strictMono.monotone h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Zext.mark_strictMono h)))
  · rintro _ ⟨a, rfl⟩
    refine ⟨toLex (Zext.mark a, -1), trivial,
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by norm_num⟩), ?_⟩
    rintro _ ⟨b, rfl⟩
    rcases le_or_gt a b with h | h
    · exact Or.inl (markHat_strictMono.monotone h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Zext.mark_strictMono h)))
  · rintro ⟨z, r⟩ - hu
    have hz : ∀ a, Zext.mark a = z → r ≠ 0 := fun a ha hr => hu ⟨a, by rw [markHat, ha, hr]; rfl⟩
    by_cases hr : r < 0
    · refine ⟨toLex (z, r / 2), trivial, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by linarith⟩),
        free z r (r / 2) fun a ha h => by linarith [h.2]⟩
    · refine ⟨toLex (z, r + 1), trivial, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by linarith⟩),
        free z r (r + 1) fun a ha h => hz a ha (by linarith [h.1])⟩
  · rintro ⟨z, r⟩ - hu
    have hz : ∀ a, Zext.mark a = z → r ≠ 0 := fun a ha hr => hu ⟨a, by rw [markHat, ha, hr]; rfl⟩
    by_cases hr : 0 < r
    · refine ⟨toLex (z, r / 2), trivial, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by linarith⟩),
        fun s hs => (free z (r / 2) r (fun a ha h => by linarith [h.1]) s hs).symm⟩
    · refine ⟨toLex (z, r - 1), trivial, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by linarith⟩),
        fun s hs => (free z (r - 1) r (fun a ha h => hz a ha (by linarith [h.2])) s hs).symm⟩
  · rintro ⟨z, r⟩ - hu
    have hz : ∀ a, Zext.mark a = z → r ≠ 0 := fun a ha hr => hu ⟨a, by rw [markHat, ha, hr]; rfl⟩
    rcases Zext.cases z with ⟨a, rfl⟩ | ⟨-, -, hbot⟩ | ⟨-, -, htop⟩
    · rcases lt_or_gt_of_ne (hz a rfl) with hr | hr
      · refine Or.inr (Or.inl ⟨markHat a, ⟨a, rfl⟩,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hr⟩), ?_⟩)
        rintro _ ⟨b, rfl⟩ hb
        rcases Prod.Lex.toLex_lt_toLex.mp hb with hb | ⟨hb, -⟩
        · exact markHat_strictMono.monotone (Zext.mark_strictMono.lt_iff_lt.mp hb).le
        · simp only at hb; exact le_of_eq (by simp [markHat, hb])
      · refine Or.inl ⟨markHat a, ⟨a, rfl⟩,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hr⟩), ?_⟩
        rintro _ ⟨b, rfl⟩ hb
        rcases Prod.Lex.toLex_lt_toLex.mp hb with hb | ⟨hb, -⟩
        · exact markHat_strictMono.monotone (Zext.mark_strictMono.lt_iff_lt.mp hb).le
        · simp only at hb; exact le_of_eq (by simp [markHat, hb])
    · refine Or.inr (Or.inr (Or.inl ?_))
      rintro _ ⟨b, rfl⟩
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hbot b))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rintro _ ⟨b, rfl⟩
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (htop b))

omit [NoMaxOrder α] in
theorem botOpen_markHat_iff : BotOpen univ (range (markHat : α → Yhat α bO tO)) ↔ bO := by
  constructor
  · rintro ⟨⟨z, r⟩, -, h⟩
    rcases Zext.cases z with ⟨a, rfl⟩ | ⟨-, hb, -⟩ | ⟨-, -, htop⟩
    · obtain ⟨a', ha'⟩ := exists_lt a
      have := h _ ⟨a', rfl⟩
      exact absurd (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Zext.mark_strictMono ha'))) this.not_gt
    · exact hb
    · obtain ⟨a⟩ := ‹Nonempty α›
      have := h _ ⟨a, rfl⟩
      exact absurd (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (htop a))) this.not_gt
  · intro hb
    obtain ⟨z, hz⟩ := Zext.bot_mem (α := α) (tO := tO) hb
    refine ⟨toLex (z, 0), trivial, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hz a))

omit [NoMinOrder α] in
theorem topOpen_markHat_iff : TopOpen univ (range (markHat : α → Yhat α bO tO)) ↔ tO := by
  constructor
  · rintro ⟨⟨z, r⟩, -, h⟩
    rcases Zext.cases z with ⟨a, rfl⟩ | ⟨-, -, hbot⟩ | ⟨-, ht, -⟩
    · obtain ⟨a', ha'⟩ := exists_gt a
      have := h _ ⟨a', rfl⟩
      exact absurd (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Zext.mark_strictMono ha'))) this.not_gt
    · obtain ⟨a⟩ := ‹Nonempty α›
      have := h _ ⟨a, rfl⟩
      exact absurd (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hbot a))) this.not_gt
    · exact ht
  · intro ht
    obtain ⟨z, hz⟩ := Zext.top_mem (α := α) (bO := bO) ht
    refine ⟨toLex (z, 0), trivial, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hz a))

/-- The colouring of `Ŷ` by the `ℚ`-coordinate. -/
def colHat (u : Yhat α bO tO) : Bool := qOdd (ofLex u).2

omit [NoMinOrder α] [NoMaxOrder α] in
theorem colourDense_colHat : ColourDense (colHat : Yhat α bO tO → Bool) := by
  refine colourDense_of ?_ ?_ ?_ ?_
  · rintro k ⟨z, r⟩ ⟨z', r'⟩ h
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨rfl, h⟩
    · obtain ⟨s, h1, -, hs⟩ := exists_qOdd_btwn k (lt_add_one r)
      exact ⟨toLex (z, s), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h1⟩),
        Prod.Lex.toLex_lt_toLex.mpr (Or.inl h), hs⟩
    · obtain ⟨s, h1, h2, hs⟩ := exists_qOdd_btwn k h
      exact ⟨toLex (z, s), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h1⟩),
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h2⟩), hs⟩
  · rintro k ⟨z, r⟩
    obtain ⟨s, h1, -, hs⟩ := exists_qOdd_btwn k (lt_add_one r)
    exact ⟨toLex (z, s), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h1⟩), hs⟩
  · rintro k ⟨z, r⟩
    obtain ⟨s, -, h2, hs⟩ := exists_qOdd_btwn k (sub_one_lt r)
    exact ⟨toLex (z, s), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h2⟩), hs⟩
  · intro k
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨s, -, -, hs⟩ := exists_qOdd_btwn k (zero_lt_one' ℚ)
    exact ⟨toLex (Zext.mark a, s), hs⟩

end Yhat

/-! ### Open convex subsets of `X` -/

/-- An open convex subset of `X`: order-connected, nonempty, without min or max. -/
structure IsOpenConvex (K : Set X) : Prop where
  ordConnected : K.OrdConnected
  nonempty : K.Nonempty
  noMin : ∀ x ∈ K, ∃ y ∈ K, y < x
  noMax : ∀ x ∈ K, ∃ y ∈ K, x < y

theorem IsOpenConvex.univ : IsOpenConvex (univ : Set X) :=
  ⟨ordConnected_univ, univ_nonempty, fun x _ => let ⟨y, hy⟩ := exists_lt x; ⟨y, trivial, hy⟩,
    fun x _ => let ⟨y, hy⟩ := exists_gt x; ⟨y, trivial, hy⟩⟩

namespace IsOpenConvex

variable {K : Set X} (hK : IsOpenConvex K)
include hK

theorem exists_q_lt {x : X} (hx : x ∈ K) : ∃ y ∈ K, y.q < x.q := by
  induction h : x.i using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨y, hy, hyx⟩ := hK.noMin x hx
    rcases X.lt_iff.mp hyx with h' | ⟨h', h''⟩
    · exact ⟨y, hy, h'⟩
    · obtain ⟨z, hz, hzq⟩ := ih y.i (h ▸ h'') hy rfl
      exact ⟨z, hz, h' ▸ hzq⟩

theorem exists_q_gt {x : X} (hx : x ∈ K) : ∃ y ∈ K, x.q < y.q := by
  induction h : bsize x.q - x.i using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨y, hy, hxy⟩ := hK.noMax x hx
    rcases X.lt_iff.mp hxy with h' | ⟨h', h''⟩
    · exact ⟨y, hy, h'⟩
    · have := y.i_lt
      obtain ⟨z, hz, hzq⟩ := ih (bsize y.q - y.i) (by rw [← h, h']; omega) hy rfl
      exact ⟨z, hz, h' ▸ hzq⟩

theorem pt_mem {x : X} (hx : x ∈ K) : X.pt x.q ∈ K := by
  obtain ⟨y, hy, hyq⟩ := hK.exists_q_lt hx
  exact hK.ordConnected.out hy hx ⟨(X.lt_pt_iff.mpr hyq).le, X.pt_le_iff.mpr le_rfl⟩

/-- The block indices of `K`. -/
def J (_hK : IsOpenConvex K) : Set ℚ := {r | X.pt r ∈ K}

theorem colourDense_J : ColourDense (fun r : hK.J => qOdd r.val) := by
  have btw : ∀ k (a b : hK.J), a < b → ∃ z : hK.J, a < z ∧ z < b ∧ qOdd z.val = k := by
    intro k a b hab
    obtain ⟨s, h1, h2, hs⟩ := exists_qOdd_btwn k (show a.val < b.val from hab)
    exact ⟨⟨s, hK.ordConnected.out a.property b.property ⟨(X.pt_lt_pt.mpr h1).le, (X.pt_lt_pt.mpr h2).le⟩⟩,
      h1, h2, hs⟩
  have gt : ∀ a : hK.J, ∃ b : hK.J, a < b := fun a => by
    obtain ⟨y, hy, hq⟩ := hK.exists_q_gt a.property
    exact ⟨⟨y.q, hK.pt_mem hy⟩, show a.val < y.q from hq⟩
  have lt : ∀ a : hK.J, ∃ b : hK.J, b < a := fun a => by
    obtain ⟨y, hy, hq⟩ := hK.exists_q_lt a.property
    exact ⟨⟨y.q, hK.pt_mem hy⟩, show y.q < a.val from hq⟩
  refine colourDense_of btw ?_ ?_ ?_
  · intro k a
    obtain ⟨b, hb⟩ := gt a
    obtain ⟨z, h1, -, hz⟩ := btw k a b hb
    exact ⟨z, h1, hz⟩
  · intro k a
    obtain ⟨b, hb⟩ := lt a
    obtain ⟨z, -, h2, hz⟩ := btw k b a hb
    exact ⟨z, h2, hz⟩
  · intro k
    obtain ⟨x, hx⟩ := hK.nonempty
    let a : hK.J := ⟨x.q, hK.pt_mem hx⟩
    obtain ⟨b, hb⟩ := gt a
    obtain ⟨z, -, -, hz⟩ := btw k a b hb
    exact ⟨z, hz⟩

end IsOpenConvex

/-- Tame embeddings into an open convex set (`exists_tameIn`). -/
theorem exists_tameIn (α : Type*) [LinearOrder α] [Countable α] [Nonempty α] [NoMinOrder α]
    [NoMaxOrder α] {K : Set X} (hK : IsOpenConvex K) (bO tO : Prop) :
    ∃ h : α → X, StrictMono h ∧ (∀ a, h a ∈ K) ∧ TameIn K (range h) ∧
      (BotOpen K (range h) ↔ bO) ∧ (TopOpen K (range h) ↔ tO) := by
  classical
  have : Countable (Yhat α bO tO) := inferInstanceAs (Countable (Zext α bO tO × ℚ))
  obtain ⟨ι, hι⟩ := exists_colourIso (colourDense_colHat (α := α) (bO := bO) (tO := tO))
    hK.colourDense_J
  let φ : Yhat α bO tO → X := fun u => X.pt (ι u).val
  let ψ : X → Yhat α bO tO := fun x =>
    if h : x.q ∈ hK.J then ι.symm ⟨x.q, h⟩ else markHat (Classical.arbitrary α)
  have hφ : StrictMono φ := fun u v huv => X.pt_strictMono (ι.strictMono huv)
  have hφK : ∀ u, φ u ∈ K := fun u => (ι u).property
  have hJ : ∀ x ∈ K, x.q ∈ hK.J := fun x hx => hK.pt_mem hx
  have hgal : ∀ x ∈ K, ∀ u, φ u ≤ x ↔ u ≤ ψ x := by
    intro x hx u
    simp only [φ, ψ, dite_eq_left_of_eq_true (eq_true (hJ x hx)), X.pt_le_iff]
    rw [OrderIso.le_symm_apply]
    exact Iff.rfl
  have hhit : ∀ x ∈ K, ψ x ∈ range (markHat : α → Yhat α bO tO) → φ (ψ x) = x := by
    rintro x hx ⟨a, ha⟩
    have hψ : ψ x = ι.symm ⟨x.q, hJ x hx⟩ := dite_eq_left_of_eq_true (eq_true (hJ x hx))
    have hq : (ι (ψ x)).val = x.q := by rw [hψ, OrderIso.apply_symm_apply]
    have hcol : qOdd x.q = true := by
      rw [← hq, hι (ψ x), ← ha]
      exact qOdd_zero
    change X.pt (ι (ψ x)).val = x
    rw [hq]
    exact (X.eq_pt_of_qOdd hcol).symm
  obtain ⟨h1, h2, h3⟩ := TameIn.transfer hφ hφK hgal hhit tameIn_markHat
  refine ⟨φ ∘ markHat, hφ.comp markHat_strictMono, fun a => hφK _, ?_, ?_, ?_⟩
  · rw [range_comp]; exact h1
  · rw [range_comp, h2]; exact botOpen_markHat_iff
  · rw [range_comp, h3]; exact topOpen_markHat_iff

end R_101578

end DartLean
