module

public import DartLean.Slop.RingProperties.P_132.Def
public import TauCeti.RingTheory.UniversallyCatenary

@[expose] public section

/-! # Bridges between TauCeti and DART notions of catenary rings

* `isCatenaryOrder_iff_isCatenary`: on any partial order, `IsCatenaryOrder` (saturated chains
  exist between comparable elements and have equal lengths) is TauCeti's `Order.IsCatenary`
  (strict chains are bounded and saturated chains have equal lengths).  Bounded strict chains
  follow from existence: refine a strict chain step by step to a saturated chain of at least the
  same length, whose length is the common one.  Conversely bounded strict chains give saturated
  ones (`TauCeti.Order.IsCatenary.exists_covBy_series`).
* `P_131_iff`: `P_131` is `TauCeti.Excellence.IsCatenary`, for every commutative ring.
* `isUniversallyCatenary_iff`, `P_132_iff`: TauCeti's `IsUniversallyCatenary` is "Noetherian and
  `P_132`" (DART's `P_132` has no Noetherian clause).
-/

universe u

namespace DartLean

section Order

variable {α : Type*} [PartialOrder α]

/-- A saturated chain, read as a series of covering pairs. -/
def IsSaturatedChain.toCovBy {p q : α} {s : LTSeries α} (h : IsSaturatedChain p q s) :
    RelSeries {(x, y) : α × α | x ⋖ y} :=
  ⟨s.length, s, h.2.2⟩

/-- A series of covering pairs, read as a strict chain. -/
def covBySeriesToLT (c : RelSeries {(x, y) : α × α | x ⋖ y}) : LTSeries α :=
  c.map ⟨id, fun h ↦ CovBy.lt h⟩

theorem isSaturatedChain_covBySeriesToLT (c : RelSeries {(x, y) : α × α | x ⋖ y}) :
    IsSaturatedChain c.head c.last (covBySeriesToLT c) :=
  ⟨rfl, rfl, fun i ↦ c.step i⟩

/-- Under the existence half of `IsCatenaryOrder`, every strict chain refines to a series of
covering pairs with the same endpoints and at least the same length. -/
theorem exists_covBy_series_length_ge
    (hex : ∀ p q : α, p ≤ q → ∃ s : LTSeries α, IsSaturatedChain p q s) (u : LTSeries α) :
    ∃ c : RelSeries {(x, y) : α × α | x ⋖ y},
      c.head = u.head ∧ c.last = u.last ∧ u.length ≤ c.length := by
  induction u using RelSeries.inductionOn with
  | singleton x => exact ⟨RelSeries.singleton _ x, rfl, rfl, le_rfl⟩
  | cons p x hx ih =>
    obtain ⟨c, hch, hcl, hcle⟩ := ih
    obtain ⟨s, hs⟩ := hex x p.head (le_of_lt hx)
    have hpos : 1 ≤ s.length := by
      by_contra h0
      have : s.length = 0 := by omega
      have hhl : s.head = s.last := by
        simp only [RelSeries.head, RelSeries.last]
        congr 1
        ext
        simp [this]
      exact (ne_of_lt hx) (hs.1.symm.trans (hhl.trans hs.2.1))
    refine ⟨hs.toCovBy.smash c (hs.2.1.trans hch.symm), ?_, ?_, ?_⟩
    · exact (RelSeries.head_smash _).trans hs.1
    · exact ((RelSeries.last_smash _).trans hcl).trans (RelSeries.last_cons p x hx).symm
    · rw [RelSeries.cons_length]
      exact (by omega : p.length + 1 ≤ s.length + c.length)

/-- **`IsCatenaryOrder` is TauCeti's `Order.IsCatenary`**, on every partial order. -/
theorem isCatenaryOrder_iff_isCatenary : IsCatenaryOrder α ↔ TauCeti.Order.IsCatenary α := by
  constructor
  · rintro ⟨hex, hlen⟩
    refine ⟨fun a b ↦ ?_, fun {s t} hh hl ↦ ?_⟩
    · by_cases hab : a ≤ b
      · obtain ⟨s₀, hs₀⟩ := hex a b hab
        refine ⟨s₀.length, fun u hua hub ↦ ?_⟩
        obtain ⟨c, hch, hcl, hcle⟩ := exists_covBy_series_length_ge hex u
        have hc := isSaturatedChain_covBySeriesToLT c
        rw [hch, hcl, hua, hub] at hc
        exact hcle.trans (hlen a b _ _ hc hs₀).le
      · exact ⟨0, fun u hua hub ↦ (hab (hua ▸ hub ▸ u.head_le_last)).elim⟩
    · have hs := isSaturatedChain_covBySeriesToLT s
      have ht := isSaturatedChain_covBySeriesToLT t
      rw [← hh, ← hl] at ht
      exact hlen _ _ _ _ hs ht
  · intro _
    refine ⟨fun p q hpq ↦ ?_, fun p q s t hs ht ↦ ?_⟩
    · obtain ⟨c, hch, hcl⟩ := TauCeti.Order.IsCatenary.exists_covBy_series hpq
      have hc := isSaturatedChain_covBySeriesToLT c
      rw [hch, hcl] at hc
      exact ⟨_, hc⟩
    · exact TauCeti.Order.IsCatenary.length_eq_of_covBy (s := hs.toCovBy) (t := ht.toCovBy)
        (hs.1.trans ht.1.symm) (hs.2.1.trans ht.2.1.symm)

end Order

/-- `IsCatenaryOrder (PrimeSpectrum R)` is TauCeti's `IsCatenary R`, for every commutative ring. -/
theorem isCatenaryOrder_primeSpectrum_iff (R : Type*) [CommRing R] :
    IsCatenaryOrder (PrimeSpectrum R) ↔ TauCeti.Excellence.IsCatenary R :=
  isCatenaryOrder_iff_isCatenary

/-- `P_131` (catenary) is TauCeti's `IsCatenary`. -/
theorem P_131_iff (R : Type u) [CommRing R] : P_131 R ↔ TauCeti.Excellence.IsCatenary R :=
  ⟨fun ⟨_, h⟩ ↦ isCatenaryOrder_iff_isCatenary.mp h,
    fun h ↦ ⟨inferInstance, isCatenaryOrder_iff_isCatenary.mpr h⟩⟩

/-- TauCeti's `IsUniversallyCatenary` is "Noetherian and `IsUniversallyCatenaryRing`". -/
theorem isUniversallyCatenary_iff (R : Type u) [CommRing R] :
    TauCeti.Excellence.IsUniversallyCatenary R ↔
      IsNoetherianRing R ∧ IsUniversallyCatenaryRing R :=
  ⟨fun h ↦ ⟨h.isNoetherianRing, fun A _ _ hA ↦
      isCatenaryOrder_iff_isCatenary.mpr (h.forall_isCatenary A hA)⟩,
    fun ⟨hN, h⟩ ↦ ⟨hN, fun B _ _ hB ↦ isCatenaryOrder_iff_isCatenary.mp (h B hB)⟩⟩

/-- For a Noetherian ring, `P_132` (universally catenary) is TauCeti's `IsUniversallyCatenary`. -/
theorem P_132_iff (R : Type u) [CommRing R] [IsNoetherianRing R] :
    P_132 R ↔ TauCeti.Excellence.IsUniversallyCatenary R :=
  ⟨fun ⟨_, h⟩ ↦ (isUniversallyCatenary_iff R).mpr ⟨inferInstance, h⟩,
    fun h ↦ ⟨inferInstance, ((isUniversallyCatenary_iff R).mp h).2⟩⟩

end DartLean
