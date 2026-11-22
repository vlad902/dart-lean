module

public import DartLean.Slop.Rings.R_217.Def

@[expose] public section

namespace DartLean

/-! # The seven left ideals of `RING_000217`

`R_217 = T_2(𝔽_2)` has exactly eight elements, and exactly **seven** left ideals.  As a left
module over itself, `R = R·e ⊕ R·f` with `e = [[1,0],[0,0]]`, `f = [[0,0],[0,1]]`; here
`R e = {[[a,0],[0,0]]}` is simple and `R f = {[[0,m],[0,b]]}` is uniserial of length `2` with
socle `R n = {[[0,m],[0,0]]}` (`n = [[0,1],[0,0]]`).  Since `Re ≅ Rn` (both are the simple module
on which `R` acts through the `(1,1)` entry), the socle `Soc(_RR) = Re ⊕ Rn = {[[a,m],[0,0]]}`
is a square of one simple module, and its submodules are its three "lines" together with `0` and
itself.  The complete list is

`⊥`, `Re`, `Rn`, `R(e+n)`, `Soc = Re ⊕ Rn`, `Rf`, `⊤`.

`R_217.ideal_cases` below is that list; it is what makes `P_70` (hereditary) and `P_77` (serial)
finite verifications. -/

namespace R_217

/-- `𝔽_2` has characteristic `2`. -/
theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by revert t; decide

/-! ### Additivity of the three matrix entries -/

theorem fst1_add (p q : R_217) : (p + q).fst.1 = p.fst.1 + q.fst.1 := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [mk_add_mk, fst_mk, fst_mk, fst_mk]

theorem fst1_mul (p q : R_217) : (p * q).fst.1 = p.fst.1 * q.fst.1 := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [mk_mul_mk, fst_mk, fst_mk, fst_mk]

theorem entry_add (p q : R_217) : (p + q).entry = p.entry + q.entry := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [mk_add_mk, entry_mk, entry_mk, entry_mk]

theorem entry_mul (p q : R_217) : (p * q).entry = p.fst.1 * q.entry + p.entry * q.fst.2 := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [mk_mul_mk, entry_mk, entry_mk, entry_mk, fst_mk, fst_mk]

/-- `R·[[1,0],[0,0]] = {[[a,0],[0,0]]}`. -/
def eIdeal : Ideal R_217 := Ideal.span {mk 1 0 0}

/-- `R·[[0,1],[0,0]] = {[[0,m],[0,0]]}` — the socle of `Rf`. -/
def nIdeal : Ideal R_217 := Ideal.span {mk 0 0 1}

/-- `R·[[1,1],[0,0]] = {[[t,t],[0,0]]}` — the third line in the socle. -/
def dIdeal : Ideal R_217 := Ideal.span {mk 1 0 1}

/-- `R·[[0,0],[0,1]] = {[[0,m],[0,b]]}`. -/
def fIdeal : Ideal R_217 := Ideal.span {mk 0 1 0}

/-- `Soc(_RR) = {[[a,m],[0,0]]}`. -/
def socIdeal : Ideal R_217 := Ideal.span {mk 1 0 0, mk 0 0 1}

theorem mem_eIdeal_iff {x : R_217} : x ∈ eIdeal ↔ ∃ a : ZMod 2, x = mk a 0 0 := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
    rw [smul_eq_mul, mk_mul_mk] at hc
    exact ⟨c₁, by rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨a, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨mk a 0 0, ?_⟩
    rw [smul_eq_mul, mk_mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

theorem mem_nIdeal_iff {x : R_217} : x ∈ nIdeal ↔ ∃ m : ZMod 2, x = mk 0 0 m := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
    rw [smul_eq_mul, mk_mul_mk] at hc
    exact ⟨c₁, by rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨m, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨mk m 0 0, ?_⟩
    rw [smul_eq_mul, mk_mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

theorem mem_dIdeal_iff {x : R_217} : x ∈ dIdeal ↔ ∃ t : ZMod 2, x = mk t 0 t := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
    rw [smul_eq_mul, mk_mul_mk] at hc
    exact ⟨c₁, by rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨t, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨mk t 0 0, ?_⟩
    rw [smul_eq_mul, mk_mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

theorem mem_fIdeal_iff {x : R_217} : x ∈ fIdeal ↔ ∃ b m : ZMod 2, x = mk 0 b m := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
    rw [smul_eq_mul, mk_mul_mk] at hc
    exact ⟨c₂, c₃, by rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨b, m, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨mk 0 b m, ?_⟩
    rw [smul_eq_mul, mk_mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

theorem mem_socIdeal_iff {x : R_217} : x ∈ socIdeal ↔ ∃ a m : ZMod 2, x = mk a 0 m := by
  constructor
  · intro hx
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
    obtain ⟨d₁, d₂, d₃, rfl⟩ := exists_mk d
    rw [smul_eq_mul, smul_eq_mul, mk_mul_mk, mk_mul_mk, mk_add_mk] at hcd
    exact ⟨c₁, d₁, by rw [← hcd]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨a, m, rfl⟩
    refine Submodule.mem_span_pair.mpr ⟨mk a 0 0, mk m 0 0, ?_⟩
    rw [smul_eq_mul, smul_eq_mul, mk_mul_mk, mk_mul_mk, mk_add_mk]
    exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

theorem socIdeal_fg : socIdeal.FG :=
  ⟨{mk 1 0 0, mk 0 0 1}, by simp [socIdeal, Ideal.span]⟩

/-! ### The inclusions among them -/

theorem eIdeal_le_socIdeal : eIdeal ≤ socIdeal := fun x hx => by
  obtain ⟨a, rfl⟩ := mem_eIdeal_iff.mp hx; exact mem_socIdeal_iff.mpr ⟨a, 0, rfl⟩

theorem nIdeal_le_socIdeal : nIdeal ≤ socIdeal := fun x hx => by
  obtain ⟨m, rfl⟩ := mem_nIdeal_iff.mp hx; exact mem_socIdeal_iff.mpr ⟨0, m, rfl⟩

theorem dIdeal_le_socIdeal : dIdeal ≤ socIdeal := fun x hx => by
  obtain ⟨t, rfl⟩ := mem_dIdeal_iff.mp hx; exact mem_socIdeal_iff.mpr ⟨t, t, rfl⟩

theorem nIdeal_le_fIdeal : nIdeal ≤ fIdeal := fun x hx => by
  obtain ⟨m, rfl⟩ := mem_nIdeal_iff.mp hx; exact mem_fIdeal_iff.mpr ⟨0, m, rfl⟩

/-! ### The classification -/

/-- The four elements of the socle. -/
theorem socIdeal_elements {x : R_217} (hx : x ∈ socIdeal) :
    x = 0 ∨ x = mk 1 0 0 ∨ x = mk 0 0 1 ∨ x = mk 1 0 1 := by
  obtain ⟨a, m, rfl⟩ := mem_socIdeal_iff.mp hx
  have hd : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hd a with rfl | rfl <;> rcases hd m with rfl | rfl
  · exact Or.inl mk_zero
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem le_nIdeal_cases {I : Ideal R_217} (h : I ≤ nIdeal) : I = ⊥ ∨ I = nIdeal := by
  by_cases hn : mk 0 0 1 ∈ I
  · refine Or.inr (le_antisymm h ?_)
    rw [nIdeal, Ideal.span_le, Set.singleton_subset_iff]
    exact hn
  · refine Or.inl (le_antisymm (fun x hx => ?_) bot_le)
    obtain ⟨m, rfl⟩ := mem_nIdeal_iff.mp (h hx)
    have hd : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hd m with rfl | rfl
    · rw [mk_zero]; exact Submodule.zero_mem _
    · exact absurd hx hn

theorem le_eIdeal_cases {I : Ideal R_217} (h : I ≤ eIdeal) : I = ⊥ ∨ I = eIdeal := by
  by_cases he : mk 1 0 0 ∈ I
  · refine Or.inr (le_antisymm h ?_)
    rw [eIdeal, Ideal.span_le, Set.singleton_subset_iff]
    exact he
  · refine Or.inl (le_antisymm (fun x hx => ?_) bot_le)
    obtain ⟨a, rfl⟩ := mem_eIdeal_iff.mp (h hx)
    have hd : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hd a with rfl | rfl
    · rw [mk_zero]; exact Submodule.zero_mem _
    · exact absurd hx he

theorem le_socIdeal_cases {I : Ideal R_217} (h : I ≤ socIdeal) :
    I = ⊥ ∨ I = eIdeal ∨ I = nIdeal ∨ I = dIdeal ∨ I = socIdeal := by
  by_cases he : mk 1 0 0 ∈ I <;> by_cases hn : mk 0 0 1 ∈ I
  · -- both generators: `I = socIdeal`
    refine Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm h ?_))))
    rw [socIdeal, Ideal.span_le]
    rintro y (rfl | rfl)
    · exact he
    · exact hn
  · -- `e ∈ I`, `n ∉ I`: `I = eIdeal`
    refine Or.inr (Or.inl (le_antisymm (fun x hx => ?_) ?_))
    · rcases socIdeal_elements (h hx) with rfl | rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact mem_eIdeal_iff.mpr ⟨1, rfl⟩
      · exact absurd hx hn
      · exfalso
        refine hn ?_
        have hsum : mk (1 : ZMod 2) 0 1 + mk (1 : ZMod 2) 0 0 = mk 0 0 1 := by
          rw [mk_add_mk]; exact mk_eq_mk_iff.mpr ⟨by decide, by decide, by decide⟩
        rw [← hsum]
        exact I.add_mem hx he
    · rw [eIdeal, Ideal.span_le, Set.singleton_subset_iff]; exact he
  · -- `n ∈ I`, `e ∉ I`: `I = nIdeal`
    refine Or.inr (Or.inr (Or.inl (le_antisymm (fun x hx => ?_) ?_)))
    · rcases socIdeal_elements (h hx) with rfl | rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact absurd hx he
      · exact mem_nIdeal_iff.mpr ⟨1, rfl⟩
      · exfalso
        refine he ?_
        have hsum : mk (1 : ZMod 2) 0 1 + mk (0 : ZMod 2) 0 1 = mk 1 0 0 := by
          rw [mk_add_mk]; exact mk_eq_mk_iff.mpr ⟨by decide, by decide, by decide⟩
        rw [← hsum]
        exact I.add_mem hx hn
    · rw [nIdeal, Ideal.span_le, Set.singleton_subset_iff]; exact hn
  · -- neither: `I = dIdeal` or `I = ⊥`
    by_cases hd : mk 1 0 1 ∈ I
    · refine Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm (fun x hx => ?_) ?_))))
      · rcases socIdeal_elements (h hx) with rfl | rfl | rfl | rfl
        · exact Submodule.zero_mem _
        · exact absurd hx he
        · exact absurd hx hn
        · exact mem_dIdeal_iff.mpr ⟨1, rfl⟩
      · rw [dIdeal, Ideal.span_le, Set.singleton_subset_iff]; exact hd
    · refine Or.inl (le_antisymm (fun x hx => ?_) bot_le)
      rcases socIdeal_elements (h hx) with rfl | rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact absurd hx he
      · exact absurd hx hn
      · exact absurd hx hd

theorem le_fIdeal_cases {I : Ideal R_217} (h : I ≤ fIdeal) :
    I = ⊥ ∨ I = nIdeal ∨ I = fIdeal := by
  by_cases hb : ∃ x ∈ I, x.fst.2 = 1
  · -- `I` contains an element with `(2,2)` entry `1`, which generates all of `Rf`
    obtain ⟨x, hxI, hx2⟩ := hb
    obtain ⟨b, m, hxm⟩ := mem_fIdeal_iff.mp (h hxI)
    have hb1 : b = 1 := by rw [hxm, fst_mk] at hx2; exact hx2
    subst hb1
    refine Or.inr (Or.inr (le_antisymm h (fun y hy => ?_)))
    obtain ⟨b', m', rfl⟩ := mem_fIdeal_iff.mp hy
    have hmul : mk 0 b' m' * x = mk 0 b' m' := by
      rw [hxm, mk_mul_mk]
      exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩
    rw [← hmul]
    exact I.mul_mem_left _ hxI
  · push Not at hb
    refine (le_nIdeal_cases (fun x hx => ?_)).imp id Or.inl
    obtain ⟨b, m, hxm⟩ := mem_fIdeal_iff.mp (h hx)
    have hb0 : b = 0 := by
      have := hb x hx
      rw [hxm, fst_mk] at this
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with h0 | h1
      · exact h0
      · exact absurd h1 this
    rw [hxm, hb0]
    exact mem_nIdeal_iff.mpr ⟨m, rfl⟩

/-- **The seven left ideals of `T_2(𝔽_2)`.** -/
theorem ideal_cases (I : Ideal R_217) :
    I = ⊥ ∨ I = eIdeal ∨ I = nIdeal ∨ I = dIdeal ∨ I = socIdeal ∨ I = fIdeal ∨ I = ⊤ := by
  by_cases hone : ∃ x ∈ I, x.fst.1 = 1 ∧ x.fst.2 = 1
  · -- an element with both diagonal entries `1` squares to `1`
    obtain ⟨x, hxI, h1, h2⟩ := hone
    obtain ⟨a, b, m, rfl⟩ := exists_mk x
    rw [fst_mk] at h1 h2
    subst h1; subst h2
    have hprod : mk (1 : ZMod 2) 1 m * mk 1 1 m = 1 := by
      rw [mk_mul_mk, ← mk_one]
      refine mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
      rw [one_mul, mul_one]
      exact zmod2_add_self m
    have hone' : (1 : R_217) ∈ I := by
      rw [← hprod]
      exact I.mul_mem_left _ hxI
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr hone'))))))
  · push Not at hone
    by_cases hf : ∃ x ∈ I, x.fst.2 = 1
    · -- `I = fIdeal`
      obtain ⟨x, hxI, hx2⟩ := hf
      obtain ⟨a, b, m, rfl⟩ := exists_mk x
      rw [fst_mk] at hx2
      subst hx2
      have ha0 : a = 0 := by
        have hn := hone _ hxI
        rw [fst_mk] at hn
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with h0 | h1
        · exact h0
        · exact absurd rfl (hn (by rw [h1]))
      subst ha0
      have hfle : fIdeal ≤ I := by
        intro y hy
        obtain ⟨b', m', rfl⟩ := mem_fIdeal_iff.mp hy
        have hmul : mk 0 b' m' * mk (0 : ZMod 2) 1 m = mk 0 b' m' := by
          rw [mk_mul_mk]
          exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩
        rw [← hmul]
        exact I.mul_mem_left _ hxI
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm (fun y hy => ?_) hfle))))))
      obtain ⟨a', b', m', rfl⟩ := exists_mk y
      have ha' : a' = 0 := by
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a' with h0 | h1
        · exact h0
        · exfalso
          -- `y` itself cannot have `(2,2)` entry `1`, …
          have hb' : b' ≠ 1 := by
            have hn := hone _ hy
            rw [fst_mk] at hn
            exact hn (by rw [h1])
          have hb0 : b' = 0 := by
            rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b' with h | h
            · exact h
            · exact absurd h hb'
          -- … so `y + [[0,0],[0,1]] ∈ I` has both diagonal entries `1`.
          have hmem : mk a' b' m' + mk 0 1 0 ∈ I :=
            I.add_mem hy (hfle (mem_fIdeal_iff.mpr ⟨1, 0, rfl⟩))
          rw [mk_add_mk, h1, hb0] at hmem
          have hcon := hone _ hmem
          rw [fst_mk] at hcon
          exact hcon (by decide) (by decide)
      rw [ha']
      exact mem_fIdeal_iff.mpr ⟨b', m', rfl⟩
    · -- everything in `I` has zero `(2,2)` entry: `I ≤ socIdeal`
      push Not at hf
      have hle : I ≤ socIdeal := by
        intro x hx
        obtain ⟨a, b, m, rfl⟩ := exists_mk x
        have hb0 : b = 0 := by
          have := hf _ hx
          rw [fst_mk] at this
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with h0 | h1
          · exact h0
          · exact absurd h1 this
        rw [hb0]
        exact mem_socIdeal_iff.mpr ⟨a, m, rfl⟩
      rcases le_socIdeal_cases hle with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end R_217

end DartLean
