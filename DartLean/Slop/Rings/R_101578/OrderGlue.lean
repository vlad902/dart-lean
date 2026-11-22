module

public import DartLean.Slop.Rings.R_101578.OrderEmbed

@[expose] public section

/-! # `exists_C_comp_eq` and the left identities (M3) in `𝒞`

* `exists_C_comp_eq`: if `f, f' : α → X` are strictly monotone with tame images
  (open end gaps), there is `n ∈ 𝒞` with `n ∘ f = f'`. `n = f' f⁻¹` on `f(α)`, and on each gap of
  `f` an `exists_tameIn` embedding into the gap of `f'` at the same cut, with end gaps open
  exactly when the cut has an endpoint on that side.
* `exists_C_comp_eq_C` (**(M2)** in `𝒞`): for `m, m' ∈ 𝒞` some `n ∈ 𝒞` has `n ∘ m = m'`.
* `exists_C_leftIdentity` (**(M3)** in `𝒞`): for finite `E ⊆ 𝒞` some `e ∈ 𝒞` has `e ∘ m = m` for
  all `m ∈ E` (`e = id` on `W = ⋃ m(X)`, and an `exists_tameIn` self-embedding of each component of
  `X ∖ W` with end gaps prescribed by the shape of `W`). The union `W` itself need *not* be tame
  (two images can approach a component of `X ∖ W` from both sides at limit cuts), which is why
  the components get nontrivial maps.
-/

namespace DartLean

namespace R_101578

open Set

/-! ### Choosing `exists_tameIn` embeddings by their data -/

/-- The hypotheses of `exists_tameIn` for a source set `S` and target `K`. -/
def LemEData (S K : Set X) : Prop :=
  IsOpenConvex K ∧ S.Nonempty ∧ (∀ s ∈ S, ∃ s' ∈ S, s' < s) ∧ (∀ s ∈ S, ∃ s' ∈ S, s < s')

open Classical in
/-- An `exists_tameIn` embedding `S → K` with end prescriptions `bO`, `tO`, chosen as a function
of the data (identity off `S`). -/
noncomputable def lemE (S K : Set X) (bO tO : Prop) : X → X :=
  if h : LemEData S K then
    have : Nonempty S := h.2.1.to_subtype
    have : NoMinOrder S := ⟨fun s => let ⟨t, ht, hts⟩ := h.2.2.1 s.val s.property; ⟨⟨t, ht⟩, hts⟩⟩
    have : NoMaxOrder S := ⟨fun s => let ⟨t, ht, hts⟩ := h.2.2.2 s.val s.property; ⟨⟨t, ht⟩, hts⟩⟩
    let g := Classical.choose (exists_tameIn S h.1 bO tO)
    fun x => if hx : x ∈ S then g ⟨x, hx⟩ else x
  else id

theorem lemE_spec {S K : Set X} (bO tO : Prop) (h : LemEData S K) :
    StrictMonoOn (lemE S K bO tO) S ∧ MapsTo (lemE S K bO tO) S K ∧
      TameIn K (lemE S K bO tO '' S) ∧ (BotOpen K (lemE S K bO tO '' S) ↔ bO) ∧
      (TopOpen K (lemE S K bO tO '' S) ↔ tO) := by
  classical
  have : Nonempty S := h.2.1.to_subtype
  have : NoMinOrder S := ⟨fun s => let ⟨t, ht, hts⟩ := h.2.2.1 s.val s.property; ⟨⟨t, ht⟩, hts⟩⟩
  have : NoMaxOrder S := ⟨fun s => let ⟨t, ht, hts⟩ := h.2.2.2 s.val s.property; ⟨⟨t, ht⟩, hts⟩⟩
  obtain ⟨hmono, hK, htame, hb, ht⟩ := Classical.choose_spec (exists_tameIn S h.1 bO tO)
  set g := Classical.choose (exists_tameIn S h.1 bO tO)
  have heq : ∀ x (hx : x ∈ S), lemE S K bO tO x = g ⟨x, hx⟩ := fun x hx => by
    simp only [lemE, h, hx, ↓reduceDIte, g]
  have himg : lemE S K bO tO '' S = range g := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (heq x hx).symm⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, heq x hx⟩
  refine ⟨fun a ha b hb' hab => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [heq a ha, heq b hb']; exact hmono hab
  · rw [heq a ha]; exact hK _
  · rw [himg]; exact htame
  · rw [himg]; exact hb
  · rw [himg]; exact ht

/-! ### Components with open gaps -/

/-- Every point outside `P` has `P`-free intervals on both sides. -/
def GapsOpen (P : Set X) : Prop :=
  ∀ y ∉ P, (∃ z, y < z ∧ ∀ v ∈ P, v < y ∨ z < v) ∧ (∃ z, z < y ∧ ∀ v ∈ P, y < v ∨ v < z)

theorem IsTameSet.gapsOpen {P : Set X} (h : IsTameSet P) : GapsOpen P := fun _ hy =>
  ⟨h.gapAbove hy, h.gapBelow hy⟩

theorem mem_comp_of_gap_above {P : Set X} {y z : X} (hy : y ∉ P) (hyz : y < z)
    (h : ∀ v ∈ P, v < y ∨ z < v) : z ∈ comp P y := fun v hv =>
  ⟨fun hv' => (h v hv).resolve_left (not_lt.mpr hv'),
    fun hv' => lt_of_lt_of_le' hyz (lt_of_le_of_ne hv' fun he => hy (he ▸ hv)).le⟩

theorem mem_comp_of_gap_below {P : Set X} {y z : X} (_hy : y ∉ P) (hzy : z < y)
    (h : ∀ v ∈ P, y < v ∨ v < z) : z ∈ comp P y := fun v hv =>
  ⟨fun hv' => lt_of_lt_of_le hzy hv', fun hv' => (h v hv).resolve_left (not_lt.mpr hv')⟩

theorem lemEData_comp {P : Set X} (hP : GapsOpen P) {x : X} (hx : x ∉ P) :
    LemEData (comp P x) (comp P x) := by
  have up : ∀ s ∈ comp P x, ∃ s' ∈ comp P x, s < s' := fun s hs => by
    obtain ⟨z, hz, h⟩ := (hP s (notMem_of_mem_comp hs)).1
    have := mem_comp_of_gap_above (notMem_of_mem_comp hs) hz h
    rw [comp_eq_of_mem hs] at this
    exact ⟨z, this, hz⟩
  have down : ∀ s ∈ comp P x, ∃ s' ∈ comp P x, s' < s := fun s hs => by
    obtain ⟨z, hz, h⟩ := (hP s (notMem_of_mem_comp hs)).2
    have := mem_comp_of_gap_below (notMem_of_mem_comp hs) hz h
    rw [comp_eq_of_mem hs] at this
    exact ⟨z, this, hz⟩
  exact ⟨⟨⟨fun a ha b hb u hu => mem_comp_of_between ha hb hu.1 hu.2⟩, ⟨x, self_mem_comp hx⟩,
    down, up⟩, ⟨x, self_mem_comp hx⟩, down, up⟩

/-- Points of one component see the same points of `P` below them. -/
theorem lt_iff_of_mem_comp {P : Set X} {x w : X} (_hx : x ∉ P) (hw : w ∈ comp P x) {v : X}
    (hv : v ∈ P) : v < w ↔ v < x := by
  constructor
  · intro h
    rcases lt_or_ge v x with h' | h'
    · exact h'
    · exact absurd ((hw v hv).1 h') (not_lt.mpr h.le)
  · intro h; exact (hw v hv).2 h.le

theorem leftClosed_congr {P : Set X} {x w : X} (hx : x ∉ P) (hw : w ∈ comp P x) :
    LeftClosed P w ↔ LeftClosed P x := by
  have hw' : w ∉ P := notMem_of_mem_comp hw
  have key := fun {v} (hv : v ∈ P) => lt_iff_of_mem_comp hx hw hv
  have key' : ∀ {v}, v ∈ P → (w < v ↔ x < v) := fun hv =>
    ⟨fun h => lt_of_not_ge fun h' => absurd ((hw _ hv).2 h') (not_lt.mpr h.le),
      fun h => (hw _ hv).1 h.le⟩
  unfold LeftClosed
  constructor
  · rintro (⟨p, hp, hpw, hm⟩ | hall)
    · exact Or.inl ⟨p, hp, (key hp).mp hpw, fun q hq hqx => hm q hq ((key hq).mpr hqx)⟩
    · exact Or.inr fun q hq => (key' hq).mp (hall q hq)
  · rintro (⟨p, hp, hpw, hm⟩ | hall)
    · exact Or.inl ⟨p, hp, (key hp).mpr hpw, fun q hq hqx => hm q hq ((key hq).mp hqx)⟩
    · exact Or.inr fun q hq => (key' hq).mpr (hall q hq)

theorem rightClosed_congr {P : Set X} {x w : X} (hx : x ∉ P) (hw : w ∈ comp P x) :
    RightClosed P w ↔ RightClosed P x := by
  have hw' : w ∉ P := notMem_of_mem_comp hw
  have key := fun {v} (hv : v ∈ P) => lt_iff_of_mem_comp hx hw hv
  have key' : ∀ {v}, v ∈ P → (w < v ↔ x < v) := fun hv =>
    ⟨fun h => lt_of_not_ge fun h' => absurd ((hw _ hv).2 h') (not_lt.mpr h.le),
      fun h => (hw _ hv).1 h.le⟩
  unfold RightClosed
  constructor
  · rintro (⟨p, hp, hpw, hm⟩ | hall)
    · exact Or.inl ⟨p, hp, (key' hp).mp hpw, fun q hq hqx => hm q hq ((key' hq).mpr hqx)⟩
    · exact Or.inr fun q hq => (key hq).mp (hall q hq)
  · rintro (⟨p, hp, hpw, hm⟩ | hall)
    · exact Or.inl ⟨p, hp, (key' hp).mpr hpw, fun q hq hqx => hm q hq ((key' hq).mp hqx)⟩
    · exact Or.inr fun q hq => (key hq).mpr (hall q hq)

/-! ### Gluing a map from its values on `P` and on the components -/

/-- The common shape of GEL and (M3): `n = φ` on `D`, and on each component `comp D x` of the
complement the chosen `exists_tameIn` embedding into `tgt x` with prescriptions `bO x`, `tO x`. -/
noncomputable def glue (D : Set X) (φ : X → X) (tgt : X → Set X) (bO tO : X → Prop) (x : X) : X :=
  open Classical in if x ∈ D then φ x else lemE (comp D x) (tgt x) (bO x) (tO x) x

/-! ### `exists_C_comp_eq` -/

section GEL

variable {α : Type*} [LinearOrder α] {f f' : α → X}

theorem exists_sameCut (hf : StrictMono f) (hf' : StrictMono f') (hF' : IsTameSet (range f'))
    {x : X} (hx : x ∉ range f) (hlim : NoLimitAt (range f) x) :
    ∃ z, z ∉ range f' ∧ ∀ a, f a < x ↔ f' a < z := by
  have hne : ∀ a, f a ≠ x := fun a h => hx ⟨a, h⟩
  have notMem : ∀ z, (∀ a, f' a < z ∨ z < f' a) → z ∉ range f' := by
    rintro z h ⟨a, rfl⟩; rcases h a with h | h <;> exact lt_irrefl _ h
  rcases hlim with ⟨_, ⟨a, rfl⟩, hax, hm⟩ | ⟨_, ⟨a, rfl⟩, hax, hm⟩ | h | h
  · obtain ⟨z, hz, h⟩ := hF'.above (mem_range_self a)
    have key : ∀ b, f a ≠ f b → (f' b < z ↔ b ≤ a) := fun b _ =>
      ⟨fun h' => hf'.le_iff_le.mp ((h _ (mem_range_self b)).resolve_right (not_lt.mpr h'.le)),
        fun h' => lt_of_le_of_lt (hf'.monotone h') hz⟩
    refine ⟨z, notMem z fun b => ?_, fun b => ?_⟩
    · rcases le_or_gt b a with h' | h'
      · exact Or.inl (lt_of_le_of_lt (hf'.monotone h') hz)
      · exact Or.inr ((h _ (mem_range_self b)).resolve_left (not_le.mpr (hf' h')))
    · constructor
      · intro hb; exact lt_of_le_of_lt (hf'.monotone (hf.le_iff_le.mp (hm _ ⟨b, rfl⟩ hb))) hz
      · intro hb
        have : b ≤ a := by
          by_contra hba; push Not at hba
          exact absurd ((h _ (mem_range_self b)).resolve_left (not_le.mpr (hf' hba))) hb.not_gt
        exact lt_of_le_of_lt (hf.monotone this) hax
  · obtain ⟨z, hz, h⟩ := hF'.below (mem_range_self a)
    refine ⟨z, notMem z fun b => ?_, fun b => ?_⟩
    · rcases le_or_gt a b with h' | h'
      · exact Or.inr (lt_of_lt_of_le hz (hf'.monotone h'))
      · exact Or.inl ((h _ (mem_range_self b)).resolve_left (not_le.mpr (hf' h')))
    · constructor
      · intro hb
        have : b < a := by
          by_contra hba; push Not at hba
          exact absurd (lt_of_lt_of_le hax (hf.monotone hba)) hb.not_gt
        exact (h _ (mem_range_self b)).resolve_left (not_le.mpr (hf' this))
      · intro hb
        have : b < a := by
          by_contra hba; push Not at hba
          exact absurd (lt_of_lt_of_le hz (hf'.monotone hba)) hb.not_gt
        by_contra hbx
        have : x < f b := lt_of_le_of_ne (not_lt.mp hbx) (hne b).symm
        exact absurd (hf.le_iff_le.mp (hm _ ⟨b, rfl⟩ this)) (not_le.mpr ‹b < a›)
  · obtain ⟨z, -, hz⟩ := hF'.bot
    refine ⟨z, notMem z fun b => Or.inr (hz _ (mem_range_self b)), fun b => ?_⟩
    exact ⟨fun hb => absurd (h _ ⟨b, rfl⟩) hb.not_gt,
      fun hb => absurd (hz _ (mem_range_self b)) hb.not_gt⟩
  · obtain ⟨z, -, hz⟩ := hF'.top
    exact ⟨z, notMem z fun b => Or.inl (hz _ (mem_range_self b)), fun b =>
      ⟨fun _ => hz _ (mem_range_self b), fun _ => h _ ⟨b, rfl⟩⟩⟩

omit [LinearOrder α] in
theorem mem_comp_range_iff {x w : X} (hx : x ∉ range f) :
    w ∈ comp (range f) x ↔ w ∉ range f ∧ ∀ a, f a < w ↔ f a < x := by
  constructor
  · intro hw
    exact ⟨notMem_of_mem_comp hw, fun a => lt_iff_of_mem_comp hx hw (mem_range_self a)⟩
  · rintro ⟨hw, h⟩ _ ⟨a, rfl⟩
    constructor
    · intro hxa
      have : ¬ f a < x := not_lt.mpr hxa
      rw [← h] at this
      exact lt_of_le_of_ne (not_lt.mp this) fun he => hw ⟨a, he.symm⟩
    · intro hax
      exact (h a).mpr (lt_of_le_of_ne hax fun he => hx ⟨a, he⟩)

/-- The gap of `f'` at the cut of `x`. -/
def tgtGEL (f f' : α → X) (x : X) : Set X := {z | z ∉ range f' ∧ ∀ a, f' a < z ↔ f a < x}

theorem leftClosed_range_iff {g : α → X} (hg : StrictMono g) {x : X} (hx : x ∉ range g) :
    LeftClosed (range g) x ↔
      (∃ a, g a < x ∧ ∀ b, g b < x → b ≤ a) ∨ ∀ b, ¬ g b < x := by
  unfold LeftClosed
  constructor
  · rintro (⟨_, ⟨a, rfl⟩, hax, hm⟩ | hall)
    · exact Or.inl ⟨a, hax, fun b hb => hg.le_iff_le.mp (hm _ ⟨b, rfl⟩ hb)⟩
    · exact Or.inr fun b hb => absurd (hall _ ⟨b, rfl⟩) hb.not_gt
  · rintro (⟨a, hax, hm⟩ | hall)
    · exact Or.inl ⟨g a, ⟨a, rfl⟩, hax, by
        rintro _ ⟨b, rfl⟩ hb; exact hg.monotone (hm b hb)⟩
    · refine Or.inr ?_
      rintro _ ⟨b, rfl⟩
      exact lt_of_le_of_ne (not_lt.mp (hall b)) fun he => hx ⟨b, he.symm⟩

theorem rightClosed_range_iff {g : α → X} (hg : StrictMono g) {x : X} (hx : x ∉ range g) :
    RightClosed (range g) x ↔
      (∃ a, ¬ g a < x ∧ ∀ b, ¬ g b < x → a ≤ b) ∨ ∀ b, g b < x := by
  have hlt : ∀ b, x < g b ↔ ¬ g b < x := fun b =>
    ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) fun he => hx ⟨b, he.symm⟩⟩
  unfold RightClosed
  constructor
  · rintro (⟨_, ⟨a, rfl⟩, hax, hm⟩ | hall)
    · exact Or.inl ⟨a, (hlt a).mp hax, fun b hb => hg.le_iff_le.mp (hm _ ⟨b, rfl⟩ ((hlt b).mpr hb))⟩
    · exact Or.inr fun b => hall _ ⟨b, rfl⟩
  · rintro (⟨a, hax, hm⟩ | hall)
    · exact Or.inl ⟨g a, ⟨a, rfl⟩, (hlt a).mpr hax, by
        rintro _ ⟨b, rfl⟩ hb; exact hg.monotone (hm b ((hlt b).mp hb))⟩
    · exact Or.inr (by rintro _ ⟨b, rfl⟩; exact hall b)

/-- Two tame strictly monotone maps differ by an element of `𝒞`. -/
theorem exists_C_comp_eq [Nonempty α] (hf : StrictMono f) (hF : IsTameSet (range f)) (hf' : StrictMono f')
    (hF' : IsTameSet (range f')) : ∃ n ∈ C, n ∘ f = f' := by
  classical
  let φ : X → X := fun x => f' (Function.invFun f x)
  let bO : X → Prop := fun x => LeftClosed (range f) x
  let tO : X → Prop := fun x => RightClosed (range f) x
  let n := glue (range f) φ (tgtGEL f f') bO tO
  have hφ : ∀ a, φ (f a) = f' a := fun a => by
    simp only [φ, Function.leftInverse_invFun hf.injective a]
  have hn_f : ∀ a, n (f a) = f' a := fun a => by
    simp only [n, glue, mem_range_self, ↓reduceIte, hφ]
  -- the target gaps
  have htgt : ∀ x, x ∉ range f → ∃ z ∈ tgtGEL f f' x, tgtGEL f f' x = comp (range f') z := by
    intro x hx
    obtain ⟨z, hz, hcut⟩ := exists_sameCut hf hf' hF' hx (hF.noLimit hx)
    refine ⟨z, ⟨hz, fun a => (hcut a).symm⟩, ?_⟩
    ext w
    rw [mem_comp_range_iff hz]
    simp only [tgtGEL, mem_ofPred_eq]
    exact and_congr_right fun _ => forall_congr' fun a => by rw [hcut]
  have hdata : ∀ x, x ∉ range f → LemEData (comp (range f) x) (tgtGEL f f' x) := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := htgt x hx
    have h1 := lemEData_comp hF.gapsOpen hx
    have h2 := lemEData_comp hF'.gapsOpen (show z ∉ range f' from hz.1)
    rw [heq]
    exact ⟨h2.1, h1.2⟩
  -- on a gap, `n` is the `exists_tameIn` map of that gap
  have hn_gap : ∀ x, x ∉ range f → ∀ w ∈ comp (range f) x,
      n w = lemE (comp (range f) x) (tgtGEL f f' x) (bO x) (tO x) w := by
    intro x hx w hw
    have hw' := notMem_of_mem_comp hw
    have hcut : ∀ a, f a < w ↔ f a < x := ((mem_comp_range_iff hx).mp hw).2
    have e1 : comp (range f) w = comp (range f) x := comp_eq_of_mem hw
    have e2 : tgtGEL f f' w = tgtGEL f f' x := by
      ext z; simp only [tgtGEL, mem_ofPred_eq, hcut]
    have e3 : bO w = bO x := propext (leftClosed_congr hx hw)
    have e4 : tO w = tO x := propext (rightClosed_congr hx hw)
    simp only [n, glue, hw', ↓reduceIte, e1, e2, e3, e4]
  have hspec := fun x (hx : x ∉ range f) => lemE_spec (bO x) (tO x) (hdata x hx)
  have hn_mem : ∀ x, x ∉ range f → n x ∈ tgtGEL f f' x := fun x hx => by
    rw [hn_gap x hx x (self_mem_comp hx)]
    exact (hspec x hx).2.1 (self_mem_comp hx)
  -- strict monotonicity
  have hmono : StrictMono n := by
    intro x y hxy
    by_cases hx : x ∈ range f <;> by_cases hy : y ∈ range f
    · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      rw [hn_f, hn_f]; exact hf' (hf.lt_iff_lt.mp hxy)
    · obtain ⟨a, rfl⟩ := hx
      rw [hn_f]; exact ((hn_mem y hy).2 a).mpr hxy
    · obtain ⟨b, rfl⟩ := hy
      rw [hn_f]
      have h1 := (hn_mem x hx)
      by_contra hcon
      have : f' b < n x := lt_of_le_of_ne (not_lt.mp hcon) fun he => h1.1 ⟨b, he⟩
      exact absurd ((h1.2 b).mp this) hxy.not_gt
    · by_cases hyc : y ∈ comp (range f) x
      · rw [hn_gap x hx x (self_mem_comp hx), hn_gap x hx y hyc]
        exact (hspec x hx).1 (self_mem_comp hx) hyc hxy
      · obtain ⟨v, ⟨a, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hyc
        · have h1' : x < f a := lt_of_le_of_ne h1 fun he => hx ⟨a, he.symm⟩
          have h2' : f a < y := lt_of_le_of_ne h2 fun he => hy ⟨a, he⟩
          have hxa : n x < f' a := by
            by_contra hcon
            have : f' a < n x :=
              lt_of_le_of_ne (not_lt.mp hcon) fun he => (hn_mem x hx).1 ⟨a, he⟩
            exact absurd (((hn_mem x hx).2 a).mp this) h1'.not_gt
          exact hxa.trans (((hn_mem y hy).2 a).mpr h2')
        · exact absurd (h1.trans h2) (not_le.mpr hxy)
  refine ⟨n, ⟨hmono, ?_⟩, funext hn_f⟩
  -- tameness by gluing over `P = range f'`
  have hP : range f' ⊆ range n := by rintro _ ⟨a, rfl⟩; exact ⟨f a, hn_f a⟩
  -- the part of `range n` in a gap of `f'`
  have hpart : ∀ z, z ∉ range f' → ∃ x, x ∉ range f ∧ comp (range f') z = tgtGEL f f' x ∧
      range n ∩ comp (range f') z =
        lemE (comp (range f) x) (tgtGEL f f' x) (bO x) (tO x) '' comp (range f) x := by
    intro z hz
    obtain ⟨x, hx, hcut⟩ := exists_sameCut hf' hf hF hz (hF'.noLimit hz)
    have hzt : z ∈ tgtGEL f f' x := ⟨hz, hcut⟩
    obtain ⟨z₀, hz₀, heq⟩ := htgt x hx
    have hcomp : comp (range f') z = tgtGEL f f' x := by
      rw [heq]; rw [heq] at hzt; exact comp_eq_of_mem hzt
    refine ⟨x, hx, hcomp, ?_⟩
    rw [hcomp]
    ext w
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      have hyf : y ∉ range f := by
        rintro ⟨a, rfl⟩; rw [hn_f] at hy; exact hy.1 ⟨a, rfl⟩
      have hyc : y ∈ comp (range f) x := by
        rw [mem_comp_range_iff hx]
        refine ⟨hyf, fun a => ?_⟩
        rw [← (hn_mem y hyf).2 a, hy.2 a]
      exact ⟨y, hyc, (hn_gap x hx y hyc).symm⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← hn_gap x hx y hy]
      refine ⟨⟨y, rfl⟩, ?_⟩
      rw [hn_gap x hx y hy]
      exact (hspec x hx).2.1 hy
  have hcut_iff : ∀ z, z ∉ range f' → ∀ x, x ∉ range f → comp (range f') z = tgtGEL f f' x →
      ∀ a, f' a < z ↔ f a < x := by
    intro z hz x hx hc a
    have : z ∈ tgtGEL f f' x := hc ▸ self_mem_comp hz
    exact this.2 a
  refine isTameSet_of_decomp hP (fun p hp => hF'.above hp) (fun p hp => hF'.below hp)
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_
  · obtain ⟨x, hx, hc, hn⟩ := hpart z hz
    rw [hn, hc]; exact (hspec x hx).2.2.1
  · obtain ⟨x, hx, hc, hn⟩ := hpart z hz
    rw [hn, hc, (hspec x hx).2.2.2.1]
    have hcut := hcut_iff z hz x hx hc
    change LeftClosed (range f) x ↔ LeftClosed (range f') z
    rw [leftClosed_range_iff hf hx, leftClosed_range_iff hf' hz]
    simp only [hcut]
  · obtain ⟨x, hx, hc, hn⟩ := hpart z hz
    rw [hn, hc, (hspec x hx).2.2.2.2]
    have hcut := hcut_iff z hz x hx hc
    change RightClosed (range f) x ↔ RightClosed (range f') z
    rw [rightClosed_range_iff hf hx, rightClosed_range_iff hf' hz]
    simp only [hcut]
  · obtain ⟨z, -, hz⟩ := hF'.bot
    exact ⟨z, fun h => lt_irrefl z (hz z h), fun p hp => hz p hp⟩
  · obtain ⟨z, -, hz⟩ := hF'.top
    exact ⟨z, fun h => lt_irrefl z (hz z h), fun p hp => hz p hp⟩

end GEL

/-- **(M2)** in `𝒞` (GEL with `Y = X`). -/
theorem exists_C_comp_eq_C {m m' : X → X} (hm : m ∈ C) (hm' : m' ∈ C) : ∃ n ∈ C, n ∘ m = m' :=
  exists_C_comp_eq hm.1 hm.2 hm'.1 hm'.2

/-! ### (M3) -/

theorem exists_gt_forall_finset {ι : Type*} (E : Finset ι) (y : X) (P : ι → X → Prop)
    (hP : ∀ i z z', y < z' → z' ≤ z → P i z → P i z') (h : ∀ i ∈ E, ∃ z, y < z ∧ P i z) :
    ∃ z, y < z ∧ ∀ i ∈ E, P i z := by
  classical
  induction E using Finset.induction_on with
  | empty => obtain ⟨z, hz⟩ := exists_gt y; exact ⟨z, hz, by simp⟩
  | insert j E _ ih =>
    obtain ⟨z₁, hz₁, hP₁⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨z₂, hz₂, hP₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min z₁ z₂, lt_min hz₁ hz₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hP i z₁ _ (lt_min hz₁ hz₂) (min_le_left _ _) hP₁
    · exact hP i z₂ _ (lt_min hz₁ hz₂) (min_le_right _ _) (hP₂ i hi)

theorem exists_lt_forall_finset {ι : Type*} (E : Finset ι) (y : X) (P : ι → X → Prop)
    (hP : ∀ i z z', z' < y → z ≤ z' → P i z → P i z') (h : ∀ i ∈ E, ∃ z, z < y ∧ P i z) :
    ∃ z, z < y ∧ ∀ i ∈ E, P i z := by
  classical
  induction E using Finset.induction_on with
  | empty => obtain ⟨z, hz⟩ := exists_lt y; exact ⟨z, hz, by simp⟩
  | insert j E _ ih =>
    obtain ⟨z₁, hz₁, hP₁⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨z₂, hz₂, hP₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max z₁ z₂, max_lt hz₁ hz₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hP i z₁ _ (max_lt hz₁ hz₂) (le_max_left _ _) hP₁
    · exact hP i z₂ _ (max_lt hz₁ hz₂) (le_max_right _ _) (hP₂ i hi)

theorem exists_forall_finset_up {ι : Type*} (E : Finset ι) (Q : ι → X → Prop)
    (hQ : ∀ i z z', z ≤ z' → Q i z → Q i z') (h : ∀ i ∈ E, ∃ z, Q i z) :
    ∃ z, ∀ i ∈ E, Q i z := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨X.pt 0, by simp⟩
  | insert j E _ ih =>
    obtain ⟨z₁, hQ₁⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨z₂, hQ₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max z₁ z₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hQ i z₁ _ (le_max_left _ _) hQ₁
    · exact hQ i z₂ _ (le_max_right _ _) (hQ₂ i hi)

theorem exists_forall_finset_down {ι : Type*} (E : Finset ι) (Q : ι → X → Prop)
    (hQ : ∀ i z z', z' ≤ z → Q i z → Q i z') (h : ∀ i ∈ E, ∃ z, Q i z) :
    ∃ z, ∀ i ∈ E, Q i z := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨X.pt 0, by simp⟩
  | insert j E _ ih =>
    obtain ⟨z₁, hQ₁⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨z₂, hQ₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min z₁ z₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hQ i z₁ _ (min_le_left _ _) hQ₁
    · exact hQ i z₂ _ (min_le_right _ _) (hQ₂ i hi)

/-- **(M3)** in `𝒞`. -/
theorem exists_C_leftIdentity (E : Finset (X → X)) (hE : ∀ m ∈ E, m ∈ C) :
    ∃ e ∈ C, ∀ m ∈ E, e ∘ m = m := by
  classical
  let W : Set X := ⋃ m ∈ E, range m
  have memW : ∀ {v}, v ∈ W ↔ ∃ m ∈ E, v ∈ range m := by simp [W]
  -- gaps of `W` are open
  have hgaps : GapsOpen W := by
    intro y hy
    have hy' : ∀ m ∈ E, y ∉ range m := fun m hm h => hy (memW.mpr ⟨m, hm, h⟩)
    constructor
    · obtain ⟨z, hz, h⟩ := exists_gt_forall_finset E y (fun m z => ∀ v ∈ range m, v < y ∨ z < v)
        (fun m z z' _ hzz h v hv => (h v hv).imp id fun h => lt_of_le_of_lt hzz h)
        fun m hm => (hE m hm).2.gapAbove (hy' m hm)
      refine ⟨z, hz, fun v hv => ?_⟩
      obtain ⟨m, hm, hv⟩ := memW.mp hv
      exact h m hm v hv
    · obtain ⟨z, hz, h⟩ := exists_lt_forall_finset E y (fun m z => ∀ v ∈ range m, y < v ∨ v < z)
        (fun m z z' _ hzz h v hv => (h v hv).imp id fun h => lt_of_lt_of_le h hzz)
        fun m hm => (hE m hm).2.gapBelow (hy' m hm)
      refine ⟨z, hz, fun v hv => ?_⟩
      obtain ⟨m, hm, hv⟩ := memW.mp hv
      exact h m hm v hv
  let bO : X → Prop := fun x => LeftClosed W x
  let tO : X → Prop := fun x => RightClosed W x
  let e := glue W id (comp W) bO tO
  have he_W : ∀ v ∈ W, e v = v := fun v hv => by simp only [e, glue, hv, ↓reduceIte, id]
  have he_gap : ∀ x, x ∉ W → ∀ w ∈ comp W x, e w = lemE (comp W x) (comp W x) (bO x) (tO x) w := by
    intro x hx w hw
    have e1 : comp W w = comp W x := comp_eq_of_mem hw
    have e3 : bO w = bO x := propext (leftClosed_congr hx hw)
    have e4 : tO w = tO x := propext (rightClosed_congr hx hw)
    simp only [e, glue, notMem_of_mem_comp hw, ↓reduceIte, e1, e3, e4]
  have hspec := fun x (hx : x ∉ W) => lemE_spec (bO x) (tO x) (lemEData_comp hgaps hx)
  have he_mem : ∀ x, x ∉ W → e x ∈ comp W x := fun x hx => by
    rw [he_gap x hx x (self_mem_comp hx)]
    exact (hspec x hx).2.1 (self_mem_comp hx)
  have hmono : StrictMono e := by
    intro x y hxy
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · rw [he_W x hx, he_W y hy]; exact hxy
    · rw [he_W x hx]; exact ((he_mem y hy) x hx).2 hxy.le
    · rw [he_W y hy]; exact ((he_mem x hx) y hy).1 hxy.le
    · by_cases hyc : y ∈ comp W x
      · rw [he_gap x hx x (self_mem_comp hx), he_gap x hx y hyc]
        exact (hspec x hx).1 (self_mem_comp hx) hyc hxy
      · obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hyc
        · exact (((he_mem x hx) v hv).1 h1).trans (((he_mem y hy) v hv).2 h2)
        · exact absurd (h1.trans h2) (not_le.mpr hxy)
  refine ⟨e, ⟨hmono, ?_⟩, fun m hm => funext fun x => he_W _ (memW.mpr ⟨m, hm, x, rfl⟩)⟩
  have hP : W ⊆ range e := fun v hv => ⟨v, he_W v hv⟩
  have hpart : ∀ x, x ∉ W → range e ∩ comp W x =
      lemE (comp W x) (comp W x) (bO x) (tO x) '' comp W x := by
    intro x hx
    ext w
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      have hyW : y ∉ W := fun h => notMem_of_mem_comp hy (by rw [he_W y h]; exact h)
      have hyc : y ∈ comp W x := by
        have e1 := comp_eq_of_mem (he_mem y hyW)
        have e2 := comp_eq_of_mem hy
        rw [← e2, e1]; exact self_mem_comp hyW
      exact ⟨y, hyc, (he_gap x hx y hyc).symm⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← he_gap x hx y hy]
      refine ⟨⟨y, rfl⟩, ?_⟩
      rw [he_gap x hx y hy]
      exact (hspec x hx).2.1 hy
  have habove : ∀ p ∈ W, ∃ z, p < z ∧ ∀ v ∈ W, v ≤ p ∨ z < v := by
    intro p _
    obtain ⟨z, hz, h⟩ := exists_gt_forall_finset E p (fun m z => ∀ v ∈ range m, v ≤ p ∨ z < v)
      (fun m z z' _ hzz h v hv => (h v hv).imp id fun h => lt_of_le_of_lt hzz h)
      fun m hm => by
        by_cases hpm : p ∈ range m
        · exact (hE m hm).2.above hpm
        · obtain ⟨z, hz, h⟩ := (hE m hm).2.gapAbove hpm
          exact ⟨z, hz, fun v hv => (h v hv).imp le_of_lt id⟩
    exact ⟨z, hz, fun v hv => let ⟨m, hm, hv⟩ := memW.mp hv; h m hm v hv⟩
  have hbelow : ∀ p ∈ W, ∃ z, z < p ∧ ∀ v ∈ W, p ≤ v ∨ v < z := by
    intro p _
    obtain ⟨z, hz, h⟩ := exists_lt_forall_finset E p (fun m z => ∀ v ∈ range m, p ≤ v ∨ v < z)
      (fun m z z' _ hzz h v hv => (h v hv).imp id fun h => lt_of_lt_of_le h hzz)
      fun m hm => by
        by_cases hpm : p ∈ range m
        · exact (hE m hm).2.below hpm
        · obtain ⟨z, hz, h⟩ := (hE m hm).2.gapBelow hpm
          exact ⟨z, hz, fun v hv => (h v hv).imp le_of_lt id⟩
    exact ⟨z, hz, fun v hv => let ⟨m, hm, hv⟩ := memW.mp hv; h m hm v hv⟩
  refine isTameSet_of_decomp hP habove hbelow (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    ?_ ?_
  · rw [hpart x hx]; exact (hspec x hx).2.2.1
  · rw [hpart x hx]; exact (hspec x hx).2.2.2.1
  · rw [hpart x hx]; exact (hspec x hx).2.2.2.2
  · obtain ⟨z, h⟩ := exists_forall_finset_down E (fun m z => ∀ v ∈ range m, z < v)
      (fun m z z' hzz h v hv => lt_of_le_of_lt hzz (h v hv))
      fun m hm => by obtain ⟨z, -, hz⟩ := (hE m hm).2.bot; exact ⟨z, hz⟩
    have hzW : ∀ p ∈ W, z < p := fun p hp => let ⟨m, hm, hp⟩ := memW.mp hp; h m hm p hp
    exact ⟨z, fun hz => lt_irrefl z (hzW z hz), hzW⟩
  · obtain ⟨z, h⟩ := exists_forall_finset_up E (fun m z => ∀ v ∈ range m, v < z)
      (fun m z z' hzz h v hv => lt_of_lt_of_le (h v hv) hzz)
      fun m hm => by obtain ⟨z, -, hz⟩ := (hE m hm).2.top; exact ⟨z, hz⟩
    have hzW : ∀ p ∈ W, p < z := fun p hp => let ⟨m, hm, hp⟩ := memW.mp hp; h m hm p hp
    exact ⟨z, fun hz => lt_irrefl z (hzW z hz), hzW⟩

end R_101578

end DartLean
