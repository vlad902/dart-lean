module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

universe u

namespace DartLean

/-! # Gabriel–Rentschler Krull dimension (deviation) of intervals and modules

R. Rentschler, P. Gabriel, *Sur la dimension des anneaux et ensembles ordonnés*, C. R. Acad. Sci.
Paris Sér. A **265** (1967), 712–715; McConnell–Robson, *Noncommutative Noetherian Rings*,
§6.1–6.2; Gordon–Robson, *Krull dimension*, Mem. AMS 133 (1973).

`KrullDev.KLE α a b` says the interval `[a, b]` of a partial order has **deviation (Krull
dimension) `≤ α`**: in every descending chain `b ≥ f 0 ≥ f 1 ≥ … ≥ a`, all but finitely many
factors `[f (i+1), f i]` are trivial or have deviation `≤ β` for some `β < α`.  For the lattice
of submodules, `KLE α ⊥ X` is "`K.dim X ≤ α`", `KLE α A ⊤` is "`K.dim (M/A) ≤ α`".

* `KLE.mono`, `KLE.of_embedding` (transport backwards along a map that is an order embedding on
  the interval; covers sub-intervals, `KLE.sub`, and isomorphic intervals);
* `KLE.extend` — **`K.dim` of an extension is the max** (modular lattices);
* `exists_KLE` — **every interval of a Noetherian (`WellFoundedGT`) partial order has a deviation**
  (MR 6.2.3);
* `KLE.small_of_injective` — **an injective endomorphism `φ` with `φ X ≤ X` has
  `K.dim (X / φ X) < K.dim X`** (Gordon–Robson): apply the definition to the chain `φⁱ X`;
* module helpers: `KLE.map` (images), `KLE.of_map_injective`, `KLE.map_of_ker` (the image of `X`
  under `f` vs `[X ⊓ ker f, X]`), `KLE.sup`. -/

namespace KrullDev

section Order

variable {P : Type u} [PartialOrder P]

/-- `KLE α a b`: the interval `[a, b]` has Gabriel–Rentschler deviation `≤ α`. -/
def KLE (α : Ordinal.{u}) (a b : P) : Prop :=
  ∀ f : ℕ → P, Antitone f → (∀ i, a ≤ f i ∧ f i ≤ b) →
    ∃ n, ∀ i ≥ n, f i ≤ f (i + 1) ∨ ∃ β, ∃ _ : β < α, KLE β (f (i + 1)) (f i)
termination_by α

theorem KLE_iff {α : Ordinal.{u}} {a b : P} :
    KLE α a b ↔ ∀ f : ℕ → P, Antitone f → (∀ i, a ≤ f i ∧ f i ≤ b) →
      ∃ n, ∀ i ≥ n, f i ≤ f (i + 1) ∨ ∃ β, ∃ _ : β < α, KLE β (f (i + 1)) (f i) := by
  rw [KLE]

theorem KLE.mono {α α' : Ordinal.{u}} {a b : P} (h : KLE α a b) (hα : α ≤ α') : KLE α' a b := by
  rw [KLE_iff] at h ⊢
  intro f hf hab
  obtain ⟨n, hn⟩ := h f hf hab
  exact ⟨n, fun i hi ↦ (hn i hi).imp_right fun ⟨β, hβ, hk⟩ ↦ ⟨β, hβ.trans_le hα, hk⟩⟩

/-- **Transport backwards along an order embedding of intervals**: if `g` maps `[a, b]` into
`[c, d]` and reflects and preserves the order there, then `KLE α c d → KLE α a b`. -/
theorem KLE.of_embedding {Q : Type u} [PartialOrder Q] (g : P → Q) (α : Ordinal.{u}) :
    ∀ (a b : P) (c d : Q), (∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → (g x ≤ g y ↔ x ≤ y)) →
      (∀ x, a ≤ x → x ≤ b → c ≤ g x ∧ g x ≤ d) → KLE α c d → KLE α a b := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  intro a b c d hemb hmap h
  rw [KLE_iff] at h ⊢
  intro f hf hab
  have hgf : Antitone (g ∘ f) := fun i j hij ↦
    (hemb _ _ (hab j).1 (hab j).2 (hab i).1 (hab i).2).mpr (hf hij)
  obtain ⟨n, hn⟩ := h (g ∘ f) hgf fun i ↦ hmap _ (hab i).1 (hab i).2
  refine ⟨n, fun i hi ↦ ?_⟩
  rcases hn i hi with h1 | ⟨β, hβ, hk⟩
  · exact Or.inl ((hemb _ _ (hab i).1 (hab i).2 (hab (i + 1)).1 (hab (i + 1)).2).mp h1)
  · refine Or.inr ⟨β, hβ, ih β hβ _ _ _ _ (fun x y hx1 hx2 hy1 hy2 ↦ ?_) (fun x hx1 hx2 ↦ ?_) hk⟩
    · exact hemb x y ((hab _).1.trans hx1) (hx2.trans (hab i).2) ((hab _).1.trans hy1)
        (hy2.trans (hab i).2)
    · have hx1' : a ≤ x := (hab _).1.trans hx1
      have hx2' : x ≤ b := hx2.trans (hab i).2
      exact ⟨(hemb _ _ (hab _).1 (hab _).2 hx1' hx2').mpr hx1,
        (hemb _ _ hx1' hx2' (hab i).1 (hab i).2).mpr hx2⟩

/-- A sub-interval has smaller deviation. -/
theorem KLE.sub {α : Ordinal.{u}} {a b a' b' : P} (h : KLE α a b) (ha : a ≤ a') (hb : b' ≤ b) :
    KLE α a' b' :=
  KLE.of_embedding id α a' b' a b (fun _ _ _ _ _ _ ↦ Iff.rfl)
    (fun _ hx1 hx2 ↦ ⟨ha.trans hx1, hx2.trans hb⟩) h

/-- A trivial interval has deviation `≤ α` for every `α`. -/
theorem KLE_of_le {α : Ordinal.{u}} {a b : P} (h : b ≤ a) : KLE α a b := by
  rw [KLE_iff]
  intro f hf hab
  refine ⟨0, fun i _ ↦ Or.inl ?_⟩
  exact ((hab i).2.trans h).trans (hab (i + 1)).1

end Order

section Modular

variable {P : Type u} [Lattice P] [IsModularLattice P]

/-- `[x, x ⊔ (y ⊓ b)]` embeds into `[x ⊓ b, y ⊓ b]` by `t ↦ t ⊓ (y ⊓ b)` (for `x ≤ y`). -/
theorem emb_lower {x y b : P} (hxy : x ≤ y) :
    (∀ s t, x ≤ s → s ≤ x ⊔ (y ⊓ b) → x ≤ t → t ≤ x ⊔ (y ⊓ b) →
      (s ⊓ (y ⊓ b) ≤ t ⊓ (y ⊓ b) ↔ s ≤ t)) ∧
    (∀ s, x ≤ s → s ≤ x ⊔ (y ⊓ b) → x ⊓ b ≤ s ⊓ (y ⊓ b) ∧ s ⊓ (y ⊓ b) ≤ y ⊓ b) := by
  have key : ∀ s, x ≤ s → s ≤ x ⊔ (y ⊓ b) → s = x ⊔ s ⊓ (y ⊓ b) := by
    intro s hs1 hs2
    calc s = (x ⊔ y ⊓ b) ⊓ s := (inf_eq_right.mpr hs2).symm
      _ = x ⊔ (y ⊓ b) ⊓ s := sup_inf_assoc_of_le _ hs1
      _ = x ⊔ s ⊓ (y ⊓ b) := by rw [inf_comm (y ⊓ b) s]
  refine ⟨fun s t hs1 hs2 ht1 ht2 ↦ ⟨fun h ↦ ?_, fun h ↦ inf_le_inf_right _ h⟩,
    fun s hs1 _ ↦ ⟨le_inf (inf_le_left.trans hs1) (le_inf (inf_le_left.trans hxy) inf_le_right),
      inf_le_right⟩⟩
  rw [key s hs1 hs2, key t ht1 ht2]
  exact sup_le_sup_left h x

/-- `[x ⊔ (y ⊓ b), y]` embeds into `[x ⊔ b, y ⊔ b]` by `t ↦ t ⊔ b` (for `x ≤ y`). -/
theorem emb_upper {x y b : P} :
    (∀ s t, x ⊔ (y ⊓ b) ≤ s → s ≤ y → x ⊔ (y ⊓ b) ≤ t → t ≤ y → (s ⊔ b ≤ t ⊔ b ↔ s ≤ t)) ∧
    (∀ s, x ⊔ (y ⊓ b) ≤ s → s ≤ y → x ⊔ b ≤ s ⊔ b ∧ s ⊔ b ≤ y ⊔ b) := by
  have key : ∀ s, x ⊔ (y ⊓ b) ≤ s → s ≤ y → s = (s ⊔ b) ⊓ y := by
    intro s hs1 hs2
    rw [sup_inf_assoc_of_le _ hs2, inf_comm, sup_eq_left.mpr (le_sup_right.trans hs1)]
  refine ⟨fun s t hs1 hs2 ht1 ht2 ↦ ⟨fun h ↦ ?_, fun h ↦ sup_le_sup_right h b⟩,
    fun s hs1 hs2 ↦ ⟨sup_le_sup_right (le_sup_left.trans hs1) b, sup_le_sup_right hs2 b⟩⟩
  rw [key s hs1 hs2, key t ht1 ht2]
  exact inf_le_inf_right y h

/-- **Deviation of an extension is the maximum.** -/
theorem KLE.extend (α : Ordinal.{u}) :
    ∀ a b c : P, a ≤ b → b ≤ c → KLE α a b → KLE α b c → KLE α a c := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  intro a b c hab hbc h1 h2
  rw [KLE_iff] at h1 h2 ⊢
  intro f hf hac
  obtain ⟨n1, hn1⟩ := h1 (fun i ↦ f i ⊓ b) (fun i j hij ↦ inf_le_inf_right b (hf hij))
    fun i ↦ ⟨le_inf (hac i).1 hab, inf_le_right⟩
  obtain ⟨n2, hn2⟩ := h2 (fun i ↦ f i ⊔ b) (fun i j hij ↦ sup_le_sup_right (hf hij) b)
    fun i ↦ ⟨le_sup_right, sup_le (hac i).2 hbc⟩
  refine ⟨max n1 n2, fun i hi ↦ ?_⟩
  set x := f (i + 1)
  set y := f i
  have hxy : x ≤ y := hf (Nat.le_succ i)
  set m := x ⊔ (y ⊓ b)
  have hxm : x ≤ m := le_sup_left
  have hmy : m ≤ y := sup_le hxy inf_le_left
  -- the lower piece `[x, m]`
  have hlow : m ≤ x ∨ ∃ β, ∃ _ : β < α, KLE β x m := by
    rcases hn1 i (le_of_max_le_left hi) with h | ⟨β, hβ, hk⟩
    · exact Or.inl (sup_le le_rfl (h.trans inf_le_left))
    · obtain ⟨he1, he2⟩ := emb_lower (b := b) hxy
      refine Or.inr ⟨β, hβ, KLE.of_embedding (fun t ↦ t ⊓ (y ⊓ b)) β x m _ _ he1 he2 ?_⟩
      have : x ⊓ (y ⊓ b) = x ⊓ b := by rw [← inf_assoc, inf_eq_left.mpr hxy]
      simpa [this] using hk
  -- the upper piece `[m, y]`
  have hup : y ≤ m ∨ ∃ β, ∃ _ : β < α, KLE β m y := by
    rcases hn2 i (le_of_max_le_right hi) with h | ⟨β, hβ, hk⟩
    · left
      calc y = (y ⊔ b) ⊓ y := (inf_eq_right.mpr le_sup_left).symm
        _ ≤ (x ⊔ b) ⊓ y := inf_le_inf_right y h
        _ = m := by rw [sup_inf_assoc_of_le _ hxy, inf_comm]
    · obtain ⟨he1, he2⟩ := emb_upper (x := x) (y := y) (b := b)
      exact Or.inr ⟨β, hβ, KLE.of_embedding (fun t ↦ t ⊔ b) β m y _ _ he1 he2 hk⟩
  rcases hlow with hl | ⟨β1, hβ1, hk1⟩ <;> rcases hup with hu | ⟨β2, hβ2, hk2⟩
  · exact Or.inl (hu.trans hl)
  · have : m = x := le_antisymm hl hxm
    exact Or.inr ⟨β2, hβ2, this ▸ hk2⟩
  · have : m = y := le_antisymm hmy hu
    exact Or.inr ⟨β1, hβ1, this ▸ hk1⟩
  · refine Or.inr ⟨max β1 β2, max_lt hβ1 hβ2, ih _ (max_lt hβ1 hβ2) x m y hxm hmy
      (hk1.mono (le_max_left _ _)) (hk2.mono (le_max_right _ _))⟩

end Modular

section Noetherian

variable {P : Type u} [PartialOrder P] [WellFoundedGT P]

/-- **Every interval of a Noetherian partial order has a deviation** (MR 6.2.3). -/
theorem exists_KLE (b : P) : ∀ a, a ≤ b → ∃ α : Ordinal.{u}, KLE α a b := by
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih =>
  intro hab
  classical
  let S := {a' : P // a < a' ∧ a' ≤ b}
  let αf : S → Ordinal.{u} := fun a' ↦ (ih a'.val a'.property.1 a'.property.2).choose
  have hαf : ∀ a' : S, KLE (αf a') a'.val b := fun a' ↦ (ih a'.val a'.property.1 a'.property.2).choose_spec
  refine ⟨(⨆ a' : S, αf a') + 1, ?_⟩
  rw [KLE_iff]
  intro f hf hfab
  by_cases hhit : ∃ k, f k ≤ a
  · obtain ⟨k, hk⟩ := hhit
    exact ⟨k, fun i hi ↦ Or.inl (((hf hi).trans hk).trans (hfab (i + 1)).1)⟩
  · push Not at hhit
    refine ⟨0, fun i _ ↦ Or.inr ?_⟩
    have hlt : a < f (i + 1) := lt_of_le_of_ne (hfab (i + 1)).1 fun h ↦ hhit (i + 1) h.ge
    let a' : S := ⟨f (i + 1), hlt, (hfab (i + 1)).2⟩
    refine ⟨αf a', ?_, (hαf a').sub le_rfl (hfab i).2⟩
    exact Order.lt_add_one_iff.mpr (le_ciSup Ordinal.bddAbove_of_small a')

end Noetherian

/-! ## Submodule lattices -/

section Module

variable {R : Type u} [Ring R] {V W : Type u} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- **An injective endomorphism lowers the deviation of the cokernel**: if `φ` is injective,
`φ X ≤ X` and `K.dim X ≤ α`, then `X / φ X` is zero or has deviation `< α`. -/
theorem KLE.small_of_injective {α : Ordinal.{u}} {X : Submodule R V} (φ : V →ₗ[R] V)
    (hφ : Function.Injective φ) (hX : X.map φ ≤ X) (h : KLE α (⊥ : Submodule R V) X) :
    X ≤ X.map φ ∨ ∃ β, ∃ _ : β < α, KLE β (X.map φ) X := by
  let f : ℕ → Submodule R V := fun i ↦ X.map (φ ^ i)
  have hsucc : ∀ i, f (i + 1) = (f i).map φ := fun i ↦ by
    simp only [f, pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
  have hf0 : f 0 = X := by simp [f, Module.End.one_eq_id]
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    induction i with
    | zero => rw [hsucc 0, hf0]; exact hX
    | succ i ih =>
      calc f (i + 1 + 1) = (f (i + 1)).map φ := hsucc (i + 1)
        _ ≤ (f i).map φ := Submodule.map_mono ih
        _ = f (i + 1) := (hsucc i).symm
  rw [KLE_iff] at h
  obtain ⟨n, hn⟩ := h f hanti fun i ↦ ⟨bot_le, hf0 ▸ hanti (Nat.zero_le i)⟩
  have hinj : Function.Injective (φ ^ n) := by
    rw [FunLike.coe_pow_eq_iterate]; exact hφ.iterate n
  have hfn : f n = X.map (φ ^ n) := rfl
  have hfn1 : f (n + 1) = (X.map φ).map (φ ^ n) := by
    simp only [f, pow_succ, Module.End.mul_eq_comp, Submodule.map_comp]
  have hemb : ∀ s t : Submodule R V, s.map (φ ^ n) ≤ t.map (φ ^ n) ↔ s ≤ t :=
    fun s t ↦ Submodule.map_le_map_iff_of_injective hinj s t
  rcases hn n le_rfl with h1 | ⟨β, hβ, hk⟩
  · left
    rw [hfn, hfn1, hemb] at h1
    exact h1
  · right
    refine ⟨β, hβ, KLE.of_embedding (fun s ↦ s.map (φ ^ n)) β (X.map φ) X _ _
      (fun s t _ _ _ _ ↦ hemb s t) (fun s hs1 hs2 ↦ ⟨?_, ?_⟩) hk⟩
    · rw [hfn1]; exact Submodule.map_mono hs1
    · rw [hfn]; exact Submodule.map_mono hs2

/-- `[⊥, f X]` embeds into `[X ⊓ ker f, X]` by `Z ↦ X ⊓ f⁻¹ Z`, so the image of `X` has deviation
at most that of `X / (X ⊓ ker f)`. -/
theorem KLE.map_of_ker {α : Ordinal.{u}} (f : V →ₗ[R] W) {X : Submodule R V}
    (h : KLE α (X ⊓ LinearMap.ker f) X) : KLE α (⊥ : Submodule R W) (X.map f) := by
  have hback : ∀ Z, Z ≤ X.map f → (X ⊓ Z.comap f).map f = Z := by
    intro Z hZ
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le f Z))
      fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hZ hz
    exact ⟨x, ⟨hx, hz⟩, rfl⟩
  refine KLE.of_embedding (fun Z ↦ X ⊓ Z.comap f) α ⊥ (X.map f) _ _
    (fun s t _ hs _ ht ↦ ⟨fun hst ↦ ?_, fun hst ↦ inf_le_inf_left X (Submodule.comap_mono hst)⟩)
    (fun Z _ _ ↦ ⟨inf_le_inf_left X (by
      intro v hv; simp [LinearMap.mem_ker.mp hv]), inf_le_left⟩) h
  rw [← hback s hs, ← hback t ht]
  exact Submodule.map_mono hst

/-- Images: `K.dim (f X) ≤ K.dim X`. -/
theorem KLE.map {α : Ordinal.{u}} (f : V →ₗ[R] W) {X : Submodule R V}
    (h : KLE α (⊥ : Submodule R V) X) : KLE α (⊥ : Submodule R W) (X.map f) :=
  KLE.map_of_ker f (h.sub bot_le le_rfl)

/-- Injective preimages: `K.dim X ≤ K.dim (f X)` for `f` injective. -/
theorem KLE.of_map_injective {α : Ordinal.{u}} (f : V →ₗ[R] W) (hf : Function.Injective f)
    {X : Submodule R V} (h : KLE α (⊥ : Submodule R W) (X.map f)) :
    KLE α (⊥ : Submodule R V) X :=
  KLE.of_embedding (fun Z ↦ Z.map f) α ⊥ X _ _
    (fun s t _ _ _ _ ↦ Submodule.map_le_map_iff_of_injective hf s t)
    (fun _ _ hZ ↦ ⟨bot_le, Submodule.map_mono hZ⟩) h

/-- `K.dim (A ⊔ B) ≤ α` when `K.dim A, K.dim B ≤ α`. -/
theorem KLE.sup {α : Ordinal.{u}} {A B : Submodule R V} (hA : KLE α ⊥ A) (hB : KLE α ⊥ B) :
    KLE α ⊥ (A ⊔ B) := by
  refine KLE.extend α ⊥ A (A ⊔ B) bot_le le_sup_left hA ?_
  -- `[A, A ⊔ B]` embeds into `[A ⊓ B, B]` by `t ↦ t ⊓ B`
  refine KLE.of_embedding (fun t ↦ t ⊓ B) α A (A ⊔ B) (A ⊓ B) B
    (fun s t hs1 hs2 ht1 ht2 ↦ ⟨fun h ↦ ?_, fun h ↦ inf_le_inf_right B h⟩)
    (fun s hs1 _ ↦ ⟨inf_le_inf_right B hs1, inf_le_right⟩) (hB.sub bot_le le_rfl)
  have key : ∀ s, A ≤ s → s ≤ A ⊔ B → s = A ⊔ s ⊓ B := by
    intro s h1 h2
    calc s = (A ⊔ B) ⊓ s := (inf_eq_right.mpr h2).symm
      _ = A ⊔ B ⊓ s := sup_inf_assoc_of_le _ h1
      _ = A ⊔ s ⊓ B := by rw [inf_comm B s]
  rw [key s hs1 hs2, key t ht1 ht2]
  exact sup_le_sup_left h A

/-- **The largest submodule of deviation `≤ α`** of a Noetherian module. -/
theorem exists_largest_KLE [IsNoetherian R V] (α : Ordinal.{u}) :
    ∃ T : Submodule R V, KLE α ⊥ T ∧ ∀ X : Submodule R V, KLE α ⊥ X → X ≤ T := by
  obtain ⟨T, hT, hmax⟩ := (wellFounded_gt (α := Submodule R V)).has_min
    {X : Submodule R V | KLE α ⊥ X} ⟨⊥, KLE_of_le le_rfl⟩
  refine ⟨T, hT, fun X hX ↦ ?_⟩
  by_contra hXT
  exact hmax (X ⊔ T) (KLE.sup hX hT)
    (lt_of_le_of_ne le_sup_right fun e ↦ hXT (e ▸ le_sup_left))

end Module

/-! ## Monotone sequences -/

section Sequences

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- A strictly monotone map bounds the deviation of an interval by that of its image bounds. -/
theorem KLE.of_strictMono (g : P → Q) (hg : StrictMono g) {α : Ordinal.{u}} {a b : P}
    (h : KLE α (g a) (g b)) : KLE α a b := by
  induction α using WellFoundedLT.induction generalizing a b with
  | _ α ih =>
    rw [KLE_iff] at h ⊢
    intro f hf hab
    obtain ⟨n, hn⟩ := h (g ∘ f) (hg.monotone.comp_antitone hf)
      (fun i ↦ ⟨hg.monotone (hab i).1, hg.monotone (hab i).2⟩)
    refine ⟨n, fun i hi ↦ ?_⟩
    rcases hn i hi with he | ⟨β, hβ, hk⟩
    · left
      by_contra hnle
      exact (not_le_of_gt (hg (lt_of_le_not_ge (hf (Nat.le_succ i)) hnle))) he
    · exact Or.inr ⟨β, hβ, ih β hβ hk⟩

private theorem KLE.prod {α : Ordinal.{u}} {a b : P} {c d : Q}
    (h₁ : KLE α a b) (h₂ : KLE α c d) : KLE α (a, c) (b, d) := by
  induction α using WellFoundedLT.induction generalizing a b c d with
  | _ α ih =>
    rw [KLE_iff] at h₁ h₂ ⊢
    intro f hf hab
    obtain ⟨n₁, hn₁⟩ := h₁ (fun i ↦ (f i).1) (fun _ _ hij ↦ (hf hij).1)
      (fun i ↦ ⟨(hab i).1.1, (hab i).2.1⟩)
    obtain ⟨n₂, hn₂⟩ := h₂ (fun i ↦ (f i).2) (fun _ _ hij ↦ (hf hij).2)
      (fun i ↦ ⟨(hab i).1.2, (hab i).2.2⟩)
    refine ⟨max n₁ n₂, fun i hi ↦ ?_⟩
    rcases hn₁ i (le_of_max_le_left hi) with he₁ | ⟨β₁, hβ₁, hk₁⟩ <;>
      rcases hn₂ i (le_of_max_le_right hi) with he₂ | ⟨β₂, hβ₂, hk₂⟩
    · exact Or.inl ⟨he₁, he₂⟩
    · exact Or.inr ⟨β₂, hβ₂, ih β₂ hβ₂ (KLE_of_le he₁) hk₂⟩
    · exact Or.inr ⟨β₁, hβ₁, ih β₁ hβ₁ hk₁ (KLE_of_le he₂)⟩
    · exact Or.inr ⟨max β₁ β₂, max_lt hβ₁ hβ₂, ih _ (max_lt hβ₁ hβ₂)
        (hk₁.mono (le_max_left _ _)) (hk₂.mono (le_max_right _ _))⟩

private theorem KLE.fin {α : Ordinal.{u}} {n : ℕ} {a b : Fin n → P}
    (h : ∀ i, KLE α (a i) (b i)) : KLE α a b := by
  induction n with
  | zero => exact KLE_of_le fun i ↦ Fin.elim0 i
  | succ n ih =>
    let g : (Fin (n + 1) → P) → P × (Fin n → P) := fun f ↦ (f 0, fun i ↦ f i.succ)
    have hg (x y : Fin (n + 1) → P) : g x ≤ g y ↔ x ≤ y := by
      exact ⟨fun hxy i ↦ Fin.cases hxy.1 (fun j ↦ hxy.2 j) i,
        fun hxy ↦ ⟨hxy 0, fun i ↦ hxy i.succ⟩⟩
    exact KLE.of_embedding g α a b (g a) (g b) (fun x y _ _ _ _ ↦ hg x y)
      (fun x hx hy ↦ ⟨(hg a x).mpr hx, (hg x b).mpr hy⟩)
      ((h 0).prod (ih (fun i ↦ h i.succ)))

variable [WellFoundedGT P]

private theorem sequence_stabilizes (f : ℕ →o P) : ∃ n, ∀ j ≥ n, f j = f n := by
  obtain ⟨_, ⟨n, rfl⟩, hmax⟩ := (wellFounded_gt (α := P)).has_min (Set.range f)
    ⟨f 0, 0, rfl⟩
  refine ⟨n, fun j hj ↦ ?_⟩
  by_contra hne
  exact hmax (f j) ⟨j, rfl⟩ (lt_of_le_of_ne (f.monotone hj) (Ne.symm hne))

private noncomputable def stabilizationIndex (f : ℕ →o P) : ℕ :=
  (sequence_stabilizes f).choose

private noncomputable def terminal (f : ℕ →o P) : P :=
  f (stabilizationIndex f)

private theorem eq_terminal (f : ℕ →o P) {n : ℕ} (hn : stabilizationIndex f ≤ n) :
    f n = terminal f :=
  (sequence_stabilizes f).choose_spec n hn

private theorem terminal_mono : Monotone (terminal (P := P)) := by
  intro f g h
  let n := max (stabilizationIndex f) (stabilizationIndex g)
  rw [← eq_terminal f (n := n) (le_max_left _ _),
    ← eq_terminal g (n := n) (le_max_right _ _)]
  exact h n

private theorem sequence_interval {α : Ordinal.{u}} {a b : P} (hab : KLE α a b)
    {f g : ℕ →o P} (hf : OrderHom.const ℕ a ≤ f) (hg : g ≤ OrderHom.const ℕ b)
    (htail : KLE α (OrderHom.const ℕ (terminal f)) (OrderHom.const ℕ (terminal g))) :
    KLE α f g := by
  let n := max (stabilizationIndex f) (stabilizationIndex g)
  let split (x : ℕ →o P) : (Fin n → P) × (ℕ →o P) :=
    (fun i ↦ x i, ⟨fun i ↦ x (n + i), fun _ _ hij ↦ x.monotone (Nat.add_le_add_left hij n)⟩)
  have hsplit (x y : ℕ →o P) : split x ≤ split y ↔ x ≤ y := by
    refine ⟨fun hxy i ↦ ?_, fun hxy ↦ ⟨fun i ↦ hxy i, fun i ↦ hxy (n + i)⟩⟩
    by_cases hi : i < n
    · exact hxy.1 ⟨i, hi⟩
    · have he := hxy.2 (i - n)
      change x (n + (i - n)) ≤ y (n + (i - n)) at he
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using he
  refine KLE.of_embedding split α f g (split f) (split g)
    (fun x y _ _ _ _ ↦ hsplit x y)
    (fun x hx hy ↦ ⟨(hsplit f x).mpr hx, (hsplit x g).mpr hy⟩) ?_
  have hprefix : KLE α (split f).1 (split g).1 :=
    KLE.fin fun i ↦ hab.sub (hf i) (hg i)
  have hconst (x : ℕ →o P) (hx : stabilizationIndex x ≤ n) :
      (split x).2 = OrderHom.const ℕ (terminal x) := by
    ext i
    exact eq_terminal x (hx.trans (Nat.le_add_right n i))
  have hshift : KLE α (split f).2 (split g).2 := by
    rw [hconst f (le_max_left _ _), hconst g (le_max_right _ _)]
    exact htail
  exact hprefix.prod hshift

/-- Monotone sequences in a Noetherian interval add at most one to its deviation. -/
theorem KLE.monotoneSequences {α : Ordinal.{u}} {a b : P} (h : KLE α a b) :
    KLE (α + 1) (OrderHom.const ℕ a) (OrderHom.const ℕ b) := by
  induction α using WellFoundedLT.induction generalizing a b with
  | _ α ih =>
    rw [KLE_iff] at h ⊢
    intro f hf hab
    obtain ⟨n, hn⟩ := h (terminal ∘ f) (terminal_mono.comp_antitone hf)
      (fun i ↦ ⟨(hab i).1 (stabilizationIndex (f i)), (hab i).2 (stabilizationIndex (f i))⟩)
    refine ⟨n, fun i hi ↦ Or.inr ⟨α, Order.lt_add_one_iff.mpr le_rfl, ?_⟩⟩
    refine sequence_interval (KLE_iff.mpr h) (hab (i + 1)).1 (hab i).2 ?_
    rcases hn i hi with he | ⟨β, hβ, hk⟩
    · exact KLE_of_le fun _ ↦ he
    · exact (ih β hβ hk).mono (Order.add_one_le_iff.mpr hβ)

end Sequences

/-! ## Left ideals -/

/-- A surjective ring homomorphism transfers an upper bound on the deviation of the
left-ideal lattice to the codomain. -/
theorem KLE.of_surjective_ringHom {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) {α : Ordinal.{u}} (h : KLE α (⊥ : Ideal R) ⊤) :
    KLE α (⊥ : Ideal S) ⊤ :=
  KLE.of_embedding (Ideal.comap f) α ⊥ ⊤ ⊥ ⊤
    (fun I J _ _ _ _ => Ideal.comap_le_comap_iff_of_surjective f hf I J)
    (fun _ _ _ => ⟨bot_le, le_top⟩) h

end KrullDev

end DartLean
